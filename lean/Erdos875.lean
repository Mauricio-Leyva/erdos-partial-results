/-!
# Erdős #875 — Pure Lean 4 Formalization (zero external dependencies)

Complete, zero-hypothesis formalization of the finite chain inequality and
quadratic growth barrier for admissible sets directly from the definition of
admissibility (`erdos-875-admissible-sums/PROOF.md`):

1. `admissible_chain_sum_bound`: For every strictly increasing positive
   admissible sequence `a` of length `n` and every `1 ≤ k ≤ n`,
   `6 * chainCardSum k n = k * (3*n*(k+1) - (k+1)*(2*k+1) + 6)` and
   `chainCardSum k n + a 0 ≤ tailSum a n k + 1`.
2. `admissible_total_sum_bound`: Setting `k = n` yields the exact cubic sum
   bound `n ^ 3 + 5 * n + 6 * a 0 ≤ 6 * prefixSum a n + 6`, which forces
   `limsup_{n→∞} a_n / n^2 ≥ 1/2` (equivalently `liminf_{x→∞} A(x)/√x ≤ √2 < 2`)
   for every infinite admissible set.
3. `admissible_quadratic_bound`: Choosing `k = (3 * n + 1) / 4` yields the
   exact quadratic lower bound `3 * n ^ 2 ≤ 16 * a (n - 1)` for every `n ≥ 1`
   (recovering Straus's 1966 exponent 2 and constant `4 / √3`).

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos875

/-- `a` is strictly increasing on `{0, ..., n - 1}`. -/
def StrictlyIncreasing (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → a i < a j

/-- Sum of `a i` over a list of indices. -/
def subsetSum (a : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => a i + subsetSum a is

/-- Strictly increasing list of natural numbers. -/
def StrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x < y ∧ StrictSorted (y :: xs)

/-- Every element of a list is strictly less than `n`. -/
def AllLt (n : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < n ∧ AllLt n xs

/-- A valid subset of `{0, ..., n - 1}` represented as a strictly sorted index list. -/
def ValidSubset (n : Nat) (l : List Nat) : Prop :=
  StrictSorted l ∧ AllLt n l

/-- `a` is admissible on `{0, ..., n - 1}`: equal nonempty subset sums must have equal size. -/
def Admissible (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ l₁ l₂, ValidSubset n l₁ → ValidSubset n l₂ →
    1 ≤ l₁.length → 1 ≤ l₂.length →
    subsetSum a l₁ = subsetSum a l₂ → l₁.length = l₂.length

/-- Consecutive integers `[start, start + 1, ..., start + len - 1]`. -/
def rangeList (start : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => start :: rangeList (start + 1) len

/-- Prefix sum `∑_{i=0}^{n-1} a i`. -/
def prefixSum (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum a n + a n

/-- Tail sum `∑_{i=n-k}^{n-1} a i`. -/
def tailSum (a : Nat → Nat) (n k : Nat) : Nat :=
  subsetSum a (rangeList (n - k) k)

/-- Exact chain index list at step `(q, s)` for subset size `r` (`1 ≤ r ≤ n`, `q < r`, `s ≤ n - r`). -/
def chainAt (n r q s : Nat) : List Nat :=
  rangeList 0 (r - 1 - q) ++ [r - 1 - q + s] ++ rangeList (n - q) q

/-- One block of `n - r` chain lists for fixed `q`. -/
def chainBlock (n r q : Nat) : Nat → List (List Nat)
  | 0 => []
  | m + 1 => chainBlock n r q m ++ [chainAt n r q m]

/-- All `q`-blocks concatenated for `q = 0, ..., lim - 1`. -/
def chainBlocks (n r : Nat) : Nat → List (List Nat)
  | 0 => []
  | q + 1 => chainBlocks n r q ++ chainBlock n r q (n - r)

/-- Full strictly-increasing chain of `r * (n - r) + 1` subsets of size `r` (`1 ≤ r ≤ n`). -/
def chainList (n r : Nat) : List (List Nat) :=
  chainBlocks n r r ++ [chainAt n r (r - 1) (n - r)]

/-- Total cardinality `∑_{r=1}^{k} (r * (n - r) + 1)` of chains `C_1, ..., C_k`. -/
def chainCardSum : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => chainCardSum k n + ((k + 1) * (n - (k + 1)) + 1)

/-- All chain sums for sizes `r = 1, ..., k`. -/
def allChainSums (a : Nat → Nat) (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => allChainSums a n k ++ (chainList n (k + 1)).map (subsetSum a)

-- ============================================================================
-- Basic list, range, and subset-sum lemmas
-- ============================================================================

private theorem subsetSum_append (a : Nat → Nat) (l₁ l₂ : List Nat) :
    subsetSum a (l₁ ++ l₂) = subsetSum a l₁ + subsetSum a l₂ := by
  induction l₁ with
  | nil => simp [subsetSum]
  | cons x xs ih => simp [subsetSum, ih, Nat.add_assoc]

private theorem rangeList_length (start len : Nat) :
    (rangeList start len).length = len := by
  induction len generalizing start with
  | zero => simp [rangeList]
  | succ m ih => simp [rangeList, ih]

private theorem rangeList_add (start m k : Nat) :
    rangeList start (m + k) = rangeList start m ++ rangeList (start + m) k := by
  induction m generalizing start with
  | zero => simp [rangeList]
  | succ m ih =>
    have h1 : m + 1 + k = (m + k) + 1 := by omega
    rw [h1]
    simp only [rangeList, List.cons_append]
    congr 1
    have h2 : start + 1 + m = start + (m + 1) := by omega
    rw [← h2]
    exact ih (start + 1)

private theorem rangeList_succ_end (start m : Nat) :
    rangeList start (m + 1) = rangeList start m ++ [start + m] := by
  simpa [rangeList] using rangeList_add start m 1

private theorem mem_rangeList {start len x : Nat} :
    x ∈ rangeList start len ↔ start ≤ x ∧ x < start + len := by
  induction len generalizing start with
  | zero => simp [rangeList]
  | succ m ih =>
    simp only [rangeList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨h1, h2⟩) <;> omega
    · intro ⟨h1, h2⟩
      by_cases h : x = start
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩

private theorem allLt_append {n : Nat} {l₁ l₂ : List Nat} :
    AllLt n (l₁ ++ l₂) ↔ AllLt n l₁ ∧ AllLt n l₂ := by
  induction l₁ with
  | nil => simp [AllLt]
  | cons x xs ih =>
    simp only [List.cons_append, AllLt, ih]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

private theorem allLt_rangeList (start len n : Nat) (h : start + len ≤ n) :
    AllLt n (rangeList start len) := by
  induction len generalizing start with
  | zero => simp [rangeList, AllLt]
  | succ m ih =>
    simp only [rangeList, AllLt]
    exact ⟨by omega, ih (start + 1) (by omega)⟩

private theorem strictSorted_rangeList (start len : Nat) :
    StrictSorted (rangeList start len) := by
  induction len generalizing start with
  | zero => simp [rangeList, StrictSorted]
  | succ m ih =>
    cases m with
    | zero => simp [rangeList, StrictSorted]
    | succ k =>
      simp only [rangeList, StrictSorted]
      exact ⟨by omega, ih (start + 1)⟩

private theorem strictSorted_append {l₁ l₂ : List Nat}
    (h₁ : StrictSorted l₁) (h₂ : StrictSorted l₂)
    (hcross : ∀ x ∈ l₁, ∀ y ∈ l₂, x < y) :
    StrictSorted (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp [StrictSorted]
      | cons y ys =>
        simp only [List.cons_append, List.nil_append, StrictSorted]
        exact ⟨hcross x (by simp) y (by simp), h₂⟩
    | cons x' xs' =>
      simp only [StrictSorted] at h₁
      simp only [List.cons_append, StrictSorted]
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      intro u hu v hv
      exact hcross u (List.mem_cons_of_mem x hu) v hv

private theorem strictSorted_lt_of_mem {x : Nat} {xs : List Nat}
    (h : StrictSorted (x :: xs)) : ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    simp only [StrictSorted] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y hy')

private theorem strictSorted_nodup {l : List Nat} (h : StrictSorted l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have htail : StrictSorted xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact h.2
    rw [List.nodup_cons]
    refine ⟨?_, ih htail⟩
    intro hx
    have hlt := strictSorted_lt_of_mem h x hx
    omega

private theorem strictlyIncreasing_mono {a : Nat → Nat} {n : Nat}
    (ha : StrictlyIncreasing a n) {i j : Nat} (hij : i ≤ j) (hj : j < n) :
    a i ≤ a j := by
  by_cases h : i = j
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (ha i j (by omega) hj)

private theorem subsetSum_le_tailSum {a : Nat → Nat} {n : Nat}
    (ha : StrictlyIncreasing a n) {l : List Nat}
    (hl : ValidSubset n l) (hlen : l.length ≤ n) :
    subsetSum a l ≤ tailSum a n l.length := by
  have haux : ∀ (m : Nat) (xs : List Nat),
      StrictSorted xs → AllLt m xs → xs.length ≤ m →
      m ≤ n →
      subsetSum a xs ≤ subsetSum a (rangeList (m - xs.length) xs.length) := by
    intro m xs
    induction xs generalizing m with
    | nil =>
      intro _ _ _ _
      simp [subsetSum, rangeList]
    | cons x rest ih =>
      intro hss hall hle hm
      simp only [List.length_cons] at hle ⊢
      have hss_rest : StrictSorted rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hss.2
      have hall_rest : AllLt m rest := hall.2
      have hgt : ∀ y ∈ rest, x < y := strictSorted_lt_of_mem hss
      -- Prove x + rest.length ≤ m - 1 by noting all elements of rest are in (x, m)
      -- Even simpler: prove by induction on rest that StrictSorted (x :: rest) ∧ AllLt m (x :: rest)
      -- implies x + rest.length < m!
      have hbound : x + rest.length < m := by
        have hstep : ∀ (u : Nat) (ys : List Nat), StrictSorted (u :: ys) → AllLt m (u :: ys) → u + ys.length < m := by
          intro u ys
          induction ys generalizing u with
          | nil =>
            intro _ ha0; simp only [List.length_nil, Nat.add_zero]; exact ha0.1
          | cons v vs ihv =>
            intro hss0 ha0
            have hlt : u < v := hss0.1
            have hrec := ihv v hss0.2 ha0.2
            simp only [List.length_cons] at hrec ⊢
            omega
        exact hstep x rest hss hall
      have hfirst : x ≤ m - (rest.length + 1) := by omega
      have ha_first : a x ≤ a (m - (rest.length + 1)) :=
        strictlyIncreasing_mono ha hfirst (by omega)
      have hrest := ih m hss_rest hall_rest (by omega) hm
      have hrange : rangeList (m - (rest.length + 1)) (rest.length + 1) =
          (m - (rest.length + 1)) :: rangeList (m - rest.length) rest.length := by
        simp only [rangeList]
        have heq : m - (rest.length + 1) + 1 = m - rest.length := by omega
        rw [heq]
      rw [hrange]
      simp only [subsetSum]
      omega
  exact haux n l hl.1 hl.2 hlen (Nat.le_refl n)

private theorem a0_le_subsetSum {a : Nat → Nat} {n : Nat}
    (ha : StrictlyIncreasing a n) {l : List Nat}
    (hl : ValidSubset n l) (hne : 1 ≤ l.length) :
    a 0 ≤ subsetSum a l := by
  cases l with
  | nil => simp at hne
  | cons x xs =>
    simp only [subsetSum]
    have hx : x < n := hl.2.1
    have h0 : a 0 ≤ a x := strictlyIncreasing_mono ha (Nat.zero_le x) hx
    omega

private theorem tailSum_mono {a : Nat → Nat} {n k₁ k₂ : Nat}
    (h12 : k₁ ≤ k₂) (hk2 : k₂ ≤ n) :
    tailSum a n k₁ ≤ tailSum a n k₂ := by
  unfold tailSum
  have h1 : k₂ = (k₂ - k₁) + k₁ := by omega
  have h2 : n - k₂ + (k₂ - k₁) = n - k₁ := by omega
  have heq : rangeList (n - k₂) k₂ =
      rangeList (n - k₂) (k₂ - k₁) ++ rangeList (n - k₁) k₁ := by
    calc rangeList (n - k₂) k₂
        = rangeList (n - k₂) ((k₂ - k₁) + k₁) := by rw [← h1]
      _ = rangeList (n - k₂) (k₂ - k₁) ++ rangeList (n - k₂ + (k₂ - k₁)) k₁ := rangeList_add _ _ _
      _ = rangeList (n - k₂) (k₂ - k₁) ++ rangeList (n - k₁) k₁ := by rw [h2]
  rw [heq, subsetSum_append]
  omega

private theorem tailSum_le_mul_last {a : Nat → Nat} {n k : Nat}
    (ha : StrictlyIncreasing a n) (hk : k ≤ n) (hn : 1 ≤ n) :
    tailSum a n k ≤ k * a (n - 1) := by
  unfold tailSum
  have haux : ∀ (start len : Nat), start + len ≤ n →
      subsetSum a (rangeList start len) ≤ len * a (n - 1) := by
    intro start len
    induction len generalizing start with
    | zero => intro _; simp [rangeList, subsetSum]
    | succ m ih =>
      intro hle
      simp only [rangeList, subsetSum]
      have h1 : a start ≤ a (n - 1) := strictlyIncreasing_mono ha (by omega) (by omega)
      have h2 := ih (start + 1) (by omega)
      have hmul : (m + 1) * a (n - 1) = a (n - 1) + m * a (n - 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
  exact haux (n - k) k (by omega)

private theorem tailSum_eq_prefixSum (a : Nat → Nat) (n : Nat) :
    tailSum a n n = prefixSum a n := by
  unfold tailSum
  simp only [Nat.sub_self]
  induction n with
  | zero => simp [rangeList, subsetSum, prefixSum]
  | succ m ih =>
    rw [rangeList_succ_end, subsetSum_append]
    simp [subsetSum, prefixSum, ih]

-- ============================================================================
-- Properties of the explicit chain `chainAt` and `chainList`
-- ============================================================================

private theorem chainAt_length (n r q s : Nat) (hq : q < r) :
    (chainAt n r q s).length = r := by
  unfold chainAt
  simp only [List.length_append, List.length_singleton, rangeList_length]
  omega

private theorem chainAt_valid (n r q s : Nat) (hr : r ≤ n) (hq : q < r) (hs : s ≤ n - r) :
    ValidSubset n (chainAt n r q s) := by
  unfold ValidSubset chainAt
  constructor
  · apply strictSorted_append
    · apply strictSorted_append (strictSorted_rangeList 0 (r - 1 - q)) (by simp [StrictSorted])
      intro x hx y hy
      rw [mem_rangeList] at hx
      simp only [List.mem_singleton] at hy
      omega
    · exact strictSorted_rangeList (n - q) q
    · intro x hx y hy
      rw [mem_rangeList] at hy
      simp only [List.mem_append, mem_rangeList, List.mem_singleton] at hx
      rcases hx with ⟨_, hx2⟩ | rfl <;> omega
  · rw [allLt_append, allLt_append]
    refine ⟨⟨allLt_rangeList 0 (r - 1 - q) n (by omega), ?_⟩,
            allLt_rangeList (n - q) q n (by omega)⟩
    simp only [AllLt]
    exact ⟨by omega, trivial⟩

private theorem chainAt_step_lt {a : Nat → Nat} {n r q s : Nat}
    (ha : StrictlyIncreasing a n) (hr : r ≤ n) (hq : q < r) (hs : s < n - r) :
    subsetSum a (chainAt n r q s) < subsetSum a (chainAt n r q (s + 1)) := by
  unfold chainAt
  simp only [subsetSum_append, subsetSum, Nat.add_zero]
  have hlt : a (r - 1 - q + s) < a (r - 1 - q + (s + 1)) :=
    ha (r - 1 - q + s) (r - 1 - q + (s + 1)) (by omega) (by omega)
  omega

private theorem chainAt_boundary (n r q : Nat) (hr : r ≤ n) (hq : q + 1 < r) :
    chainAt n r q (n - r) = chainAt n r (q + 1) 0 := by
  unfold chainAt
  have h1 : r - 1 - q = (r - 1 - (q + 1)) + 1 := by omega
  have h2 : n - (q + 1) = n - 1 - q := by omega
  have h3 : r - 1 - q + (n - r) = n - 1 - q := by omega
  have h4 : r - 1 - (q + 1) + 0 = r - 1 - (q + 1) := by omega
  rw [h3, h4]
  have hr1 : rangeList 0 (r - 1 - q) =
      rangeList 0 (r - 1 - (q + 1)) ++ [r - 1 - (q + 1)] := by
    rw [h1, rangeList_succ_end]; simp
  have hr2 : rangeList (n - (q + 1)) (q + 1) =
      [n - 1 - q] ++ rangeList (n - q) q := by
    rw [h2]
    have hstep : n - 1 - q + 1 = n - q := by omega
    simp [rangeList, hstep]
  rw [hr1, hr2]
  simp [List.append_assoc]

private theorem chainBlock_length (n r q m : Nat) :
    (chainBlock n r q m).length = m := by
  induction m with
  | zero => simp [chainBlock]
  | succ k ih => simp [chainBlock, ih]

private theorem chainBlocks_length (n r lim : Nat) :
    (chainBlocks n r lim).length = lim * (n - r) := by
  induction lim with
  | zero => simp [chainBlocks]
  | succ q ih =>
    simp only [chainBlocks, List.length_append, ih, chainBlock_length]
    rw [Nat.add_mul, Nat.one_mul]

private theorem chainList_length (n r : Nat) :
    (chainList n r).length = r * (n - r) + 1 := by
  simp [chainList, chainBlocks_length]

private theorem mem_chainBlock {n r q m : Nat} {l : List Nat} :
    l ∈ chainBlock n r q m ↔ ∃ s, s < m ∧ l = chainAt n r q s := by
  induction m with
  | zero => simp [chainBlock]
  | succ k ih =>
    simp only [chainBlock, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨s, hs, rfl⟩ | rfl)
      · exact ⟨s, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      by_cases h : s = k
      · exact Or.inr (by subst h; rfl)
      · exact Or.inl ⟨s, by omega, rfl⟩

private theorem mem_chainBlocks {n r lim : Nat} {l : List Nat} :
    l ∈ chainBlocks n r lim ↔ ∃ q s, q < lim ∧ s < n - r ∧ l = chainAt n r q s := by
  induction lim with
  | zero => simp [chainBlocks]
  | succ q ih =>
    simp only [chainBlocks, List.mem_append, ih, mem_chainBlock]
    constructor
    · rintro (⟨q', s, hq', hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨q', s, by omega, hs, rfl⟩
      · exact ⟨q, s, by omega, hs, rfl⟩
    · rintro ⟨q', s, hq', hs, rfl⟩
      by_cases h : q' = q
      · exact Or.inr ⟨s, hs, by subst h; rfl⟩
      · exact Or.inl ⟨q', s, by omega, hs, rfl⟩

private theorem mem_chainList_valid {n r : Nat} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {l : List Nat} (hl : l ∈ chainList n r) :
    ValidSubset n l ∧ l.length = r := by
  simp only [chainList, List.mem_append, mem_chainBlocks, List.mem_singleton] at hl
  rcases hl with ⟨q, s, hq, hs, rfl⟩ | rfl
  · exact ⟨chainAt_valid n r q s hrn hq (by omega), chainAt_length n r q s hq⟩
  · exact ⟨chainAt_valid n r (r - 1) (n - r) hrn (by omega) (Nat.le_refl _),
           chainAt_length n r (r - 1) (n - r) (by omega)⟩

private theorem chainBlock_lt_end {a : Nat → Nat} {n r q m : Nat}
    (ha : StrictlyIncreasing a n) (hr : r ≤ n) (hq : q < r) (hm : m ≤ n - r) :
    ∀ l ∈ chainBlock n r q m, subsetSum a l < subsetSum a (chainAt n r q m) := by
  intro l hl
  rcases mem_chainBlock.mp hl with ⟨s, hs, rfl⟩
  have hmono : ∀ t, s < t → t ≤ n - r →
      subsetSum a (chainAt n r q s) < subsetSum a (chainAt n r q t) := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro hst ht
      by_cases h : s = t
      · subst h; exact chainAt_step_lt ha hr hq (by omega)
      · exact Nat.lt_trans (ih (by omega) (by omega)) (chainAt_step_lt ha hr hq (by omega))
  exact hmono m hs hm

private theorem chainBlock_strictSorted {a : Nat → Nat} {n r q m : Nat}
    (ha : StrictlyIncreasing a n) (hr : r ≤ n) (hq : q < r) (hm : m ≤ n - r) :
    StrictSorted ((chainBlock n r q m).map (subsetSum a)) := by
  induction m with
  | zero => simp [chainBlock, StrictSorted]
  | succ k ih =>
    simp only [chainBlock, List.map_append, List.map_singleton]
    apply strictSorted_append (ih (by omega)) (by simp [StrictSorted])
    intro x hx y hy
    simp only [List.mem_map] at hx
    simp only [List.mem_singleton] at hy
    rcases hx with ⟨l, hl, rfl⟩
    subst hy
    exact chainBlock_lt_end ha hr hq (by omega) l hl

private theorem chainAt_q_le {a : Nat → Nat} {n r q₁ q₂ : Nat}
    (ha : StrictlyIncreasing a n) (hr : r ≤ n) (h12 : q₁ ≤ q₂) (hq2 : q₂ < r) :
    subsetSum a (chainAt n r q₁ 0) ≤ subsetSum a (chainAt n r q₂ 0) := by
  induction q₂ with
  | zero =>
    have : q₁ = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ q ih =>
    by_cases h : q₁ = q + 1
    · subst h; exact Nat.le_refl _
    · have hrec := ih (by omega) (by omega)
      have hstep : subsetSum a (chainAt n r q 0) ≤ subsetSum a (chainAt n r q (n - r)) := by
        by_cases hnr : n - r = 0
        · rw [hnr]; exact Nat.le_refl _
        · have hlt := chainBlock_lt_end ha hr (by omega) (Nat.le_refl (n - r))
            (chainAt n r q 0) (mem_chainBlock.mpr ⟨0, by omega, rfl⟩)
          exact Nat.le_of_lt hlt
      rw [chainAt_boundary n r q hr hq2] at hstep
      exact Nat.le_trans hrec hstep

private theorem chainBlocks_lt_at {a : Nat → Nat} {n r lim : Nat}
    (ha : StrictlyIncreasing a n) (hr : r ≤ n) (hlim : lim < r) :
    ∀ l ∈ chainBlocks n r lim, subsetSum a l < subsetSum a (chainAt n r lim 0) := by
  intro l hl
  rcases mem_chainBlocks.mp hl with ⟨q, s, hq, hs, rfl⟩
  have h1 : subsetSum a (chainAt n r q s) < subsetSum a (chainAt n r q (n - r)) :=
    chainBlock_lt_end ha hr (by omega) (Nat.le_refl _) (chainAt n r q s)
      (mem_chainBlock.mpr ⟨s, hs, rfl⟩)
  rw [chainAt_boundary n r q hr (by omega)] at h1
  have h2 := chainAt_q_le ha hr (by omega : q + 1 ≤ lim) hlim
  exact Nat.lt_of_lt_of_le h1 h2

private theorem chainBlocks_strictSorted {a : Nat → Nat} {n r lim : Nat}
    (ha : StrictlyIncreasing a n) (hr : r ≤ n) (hlim : lim ≤ r) :
    StrictSorted ((chainBlocks n r lim).map (subsetSum a)) := by
  induction lim with
  | zero => simp [chainBlocks, StrictSorted]
  | succ q ih =>
    simp only [chainBlocks, List.map_append]
    apply strictSorted_append (ih (by omega))
      (chainBlock_strictSorted ha hr (by omega) (Nat.le_refl _))
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨l₁, hl₁, rfl⟩
    rcases hy with ⟨l₂, hl₂, rfl⟩
    rcases mem_chainBlock.mp hl₂ with ⟨s, hs, rfl⟩
    have hlt := chainBlocks_lt_at ha hr (by omega : q < r) l₁ hl₁
    have hle : subsetSum a (chainAt n r q 0) ≤ subsetSum a (chainAt n r q s) := by
      cases s with
      | zero => exact Nat.le_refl _
      | succ s' =>
        exact Nat.le_of_lt (chainBlock_lt_end ha hr (by omega) (by omega)
          (chainAt n r q 0) (mem_chainBlock.mpr ⟨0, by omega, rfl⟩))
    exact Nat.lt_of_lt_of_le hlt hle

private theorem chainList_strictSorted {a : Nat → Nat} {n r : Nat}
    (ha : StrictlyIncreasing a n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    StrictSorted ((chainList n r).map (subsetSum a)) := by
  simp only [chainList, List.map_append, List.map_singleton]
  apply strictSorted_append (chainBlocks_strictSorted ha hrn (Nat.le_refl _)) (by simp [StrictSorted])
  intro x hx y hy
  simp only [List.mem_map] at hx
  simp only [List.mem_singleton] at hy
  rcases hx with ⟨l, hl, rfl⟩
  subst hy
  rcases mem_chainBlocks.mp hl with ⟨q, s, hq, hs, rfl⟩
  by_cases hlast : q = r - 1
  · subst hlast
    exact chainBlock_lt_end ha hrn (by omega) (Nat.le_refl _) (chainAt n r (r - 1) s)
      (mem_chainBlock.mpr ⟨s, hs, rfl⟩)
  · have h1 := chainBlocks_lt_at ha hrn (by omega : r - 1 < r) (chainAt n r q s)
      (mem_chainBlocks.mpr ⟨q, s, by omega, hs, rfl⟩)
    have h2 : subsetSum a (chainAt n r (r - 1) 0) ≤ subsetSum a (chainAt n r (r - 1) (n - r)) := by
      by_cases hnr : n - r = 0
      · rw [hnr]; exact Nat.le_refl _
      · have hlt := chainBlock_lt_end ha hrn (by omega) (Nat.le_refl (n - r))
          (chainAt n r (r - 1) 0) (mem_chainBlock.mpr ⟨0, by omega, rfl⟩)
        exact Nat.le_of_lt hlt
    exact Nat.lt_of_lt_of_le h1 h2

-- ============================================================================
-- Disjoint union `allChainSums`, Pigeonhole, and Exact Inequalities
-- ============================================================================

private theorem allChainSums_length (a : Nat → Nat) (n k : Nat) :
    (allChainSums a n k).length = chainCardSum k n := by
  induction k with
  | zero => simp [allChainSums, chainCardSum]
  | succ k ih =>
    simp [allChainSums, chainCardSum, ih, chainList_length]

private theorem mem_allChainSums {a : Nat → Nat} {n k x : Nat} :
    x ∈ allChainSums a n k ↔
      ∃ r l, 1 ≤ r ∧ r ≤ k ∧ l ∈ chainList n r ∧ subsetSum a l = x := by
  induction k with
  | zero =>
    simp [allChainSums]
    omega
  | succ k ih =>
    simp only [allChainSums, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨r, l, h1, h2, hl, rfl⟩ | ⟨l, hl, rfl⟩)
      · exact ⟨r, l, h1, by omega, hl, rfl⟩
      · exact ⟨k + 1, l, by omega, Nat.le_refl _, hl, rfl⟩
    · rintro ⟨r, l, h1, h2, hl, rfl⟩
      by_cases h : r = k + 1
      · subst h; exact Or.inr ⟨l, hl, rfl⟩
      · exact Or.inl ⟨r, l, h1, by omega, hl, rfl⟩

private theorem allChainSums_nodup {a : Nat → Nat} {n k : Nat}
    (ha : StrictlyIncreasing a n) (hadm : Admissible a n) (hk : k ≤ n) :
    (allChainSums a n k).Nodup := by
  induction k with
  | zero => simp [allChainSums]
  | succ k ih =>
    simp only [allChainSums]
    rw [List.nodup_append]
    refine ⟨ih (by omega), strictSorted_nodup (chainList_strictSorted ha (by omega) hk), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases mem_allChainSums.mp hx with ⟨r, l₁, hr1, hrk, hl₁, heq₁⟩
    rcases List.mem_map.mp hy with ⟨l₂, hl₂, heq₂⟩
    have hv₁ := mem_chainList_valid hr1 (by omega) hl₁
    have hv₂ := mem_chainList_valid (by omega) hk hl₂
    have hlen := hadm l₁ l₂ hv₁.1 hv₂.1 (by omega) (by omega) (heq₁.trans heq₂.symm)
    omega

private theorem allChainSums_bounds {a : Nat → Nat} {n k : Nat}
    (ha : StrictlyIncreasing a n) (hk : k ≤ n) :
    ∀ x ∈ allChainSums a n k, a 0 ≤ x ∧ x ≤ tailSum a n k := by
  intro x hx
  rcases mem_allChainSums.mp hx with ⟨r, l, hr1, hrk, hl, rfl⟩
  have hv := mem_chainList_valid hr1 (by omega) hl
  refine ⟨a0_le_subsetSum ha hv.1 (by omega), ?_⟩
  have h1 := subsetSum_le_tailSum ha hv.1 (by omega)
  rw [hv.2] at h1
  exact Nat.le_trans h1 (tailSum_mono hrk hk)

/-- Pure Lean 4 Pigeonhole Principle: a `Nodup` list in `[lo, hi]` has length `≤ hi + 1 - lo`. -/
theorem nodup_le_range :
    ∀ (xs : List Nat) (lo hi : Nat), lo ≤ hi + 1 → xs.Nodup → (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) →
      xs.length + lo ≤ hi + 1 := by
  intro xs lo hi
  induction hi generalizing xs with
  | zero =>
    intro hlohi hnd hmem
    cases xs with
    | nil => simp; omega
    | cons x rest =>
      have hx := hmem x (by simp)
      cases rest with
      | nil => simp; omega
      | cons y ys =>
        have hy := hmem y (by simp)
        have hne : x ≠ y := by
          intro heq
          subst heq
          exact (List.nodup_cons.mp hnd).1 (by simp)
        omega
  | succ hi ih =>
    intro hlohi hnd hmem
    by_cases hlo : lo ≤ hi + 1
    · by_cases hhi : hi + 1 ∈ xs
      · have hnd' : (xs.erase (hi + 1)).Nodup := hnd.erase (hi + 1)
        have hlen : (xs.erase (hi + 1)).length + 1 = xs.length := by
          have h1 := List.length_erase_of_mem hhi
          have hpos : 1 ≤ xs.length := List.length_pos_of_mem hhi
          omega
        have hmem' : ∀ x ∈ xs.erase (hi + 1), lo ≤ x ∧ x ≤ hi := by
          intro x hx
          have hsub := List.mem_of_mem_erase hx
          have hne : x ≠ hi + 1 := by
            intro heq
            subst heq
            exact List.Nodup.not_mem_erase hnd hx
          have hb := hmem x hsub
          omega
        have hrec := ih (xs.erase (hi + 1)) hlo hnd' hmem'
        omega
      · have hmem' : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi := by
          intro x hx
          have hb := hmem x hx
          have hne : x ≠ hi + 1 := fun heq => hhi (heq ▸ hx)
          omega
        have hrec := ih xs hlo hnd hmem'
        omega
    · cases xs with
      | nil => simp; omega
      | cons x _ =>
        have hx := hmem x (by simp)
        omega

/-- Exact closed form of `6 * chainCardSum k n` (subtraction-free identity). -/
theorem chainCardSum_closed (k n : Nat) (hk : k ≤ n) :
    6 * chainCardSum k n + k * (k + 1) * (2 * k + 1) =
      3 * n * k * (k + 1) + 6 * k := by
  induction k with
  | zero => simp [chainCardSum]
  | succ k ih =>
    have hih := ih (by omega)
    simp only [chainCardSum]
    have hterm : (k + 1) * (n - (k + 1)) + (k + 1) * (k + 1) = (k + 1) * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hk]
    have h1 : (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) =
        k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) := by
      grind
    have h2 : 3 * n * (k + 1) * (k + 1 + 1) =
        3 * n * k * (k + 1) + 6 * ((k + 1) * n) := by
      grind
    omega

/-- Exact `k = n` closed form: `6 * chainCardSum n n = n ^ 3 + 5 * n`. -/
theorem chainCardSum_full (n : Nat) :
    6 * chainCardSum n n = n ^ 3 + 5 * n := by
  have h := chainCardSum_closed n n (Nat.le_refl n)
  have h1 : n * (n + 1) * (2 * n + 1) + n ^ 3 + 5 * n = 3 * n * n * (n + 1) + 6 * n := by
    have p1 : n ^ 3 = n * n * n := by simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
    rw [p1]; grind
  omega

/-- **Theorem 1 (Exact Finite Chain Inequality)**: For every strictly increasing
    admissible sequence `a` on `{0, ..., n - 1}` and every `1 ≤ k ≤ n`,
    `chainCardSum k n + a 0 ≤ tailSum a n k + 1`. -/
theorem admissible_chain_sum_bound (a : Nat → Nat) (n k : Nat)
    (ha : StrictlyIncreasing a n) (hadm : Admissible a n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    chainCardSum k n + a 0 ≤ tailSum a n k + 1 := by
  have hnd := allChainSums_nodup ha hadm hkn
  have hb := allChainSums_bounds ha hkn
  have hlo : a 0 ≤ tailSum a n k + 1 := by
    have h1 : tailSum a n 1 ≤ tailSum a n k := tailSum_mono hk1 hkn
    have h2 : tailSum a n 1 = a (n - 1) := by simp [tailSum, rangeList, subsetSum]
    have h3 : a 0 ≤ a (n - 1) := strictlyIncreasing_mono ha (Nat.zero_le _) (by omega)
    omega
  have hpig := nodup_le_range (allChainSums a n k) (a 0) (tailSum a n k) hlo hnd hb
  rw [allChainSums_length] at hpig
  exact hpig

/-- **Theorem 2 (Exact Cubic Cumulative Sum Bound)**: Setting `k = n` in Theorem 1 yields
    `n ^ 3 + 5 * n + 6 * a 0 ≤ 6 * prefixSum a n + 6` for every `n ≥ 1`, which forces
    `limsup_{n→∞} a_n / n^2 ≥ 1/2` (equivalently `liminf_{x→∞} A(x)/√x ≤ √2`)
    for every infinite admissible set. -/
theorem admissible_total_sum_bound (a : Nat → Nat) (n : Nat)
    (ha : StrictlyIncreasing a n) (hadm : Admissible a n) (hn : 1 ≤ n) :
    n ^ 3 + 5 * n + 6 * a 0 ≤ 6 * prefixSum a n + 6 := by
  have h := admissible_chain_sum_bound a n n ha hadm hn (Nat.le_refl n)
  rw [tailSum_eq_prefixSum] at h
  have hclosed := chainCardSum_full n
  omega

/-- **Theorem 3 (Exact Straus Quadratic Bound)**: Choosing `k = (3 * n + 1) / 4` yields
    `3 * n ^ 2 ≤ 16 * a (n - 1)` for every `n ≥ 1` (recovering Straus 1966's exponent 2
    and constant `4 / √3` without any error term). -/
theorem admissible_quadratic_bound (a : Nat → Nat) (n : Nat)
    (ha : StrictlyIncreasing a n) (hadm : Admissible a n)
    (hpos : 1 ≤ a 0) (hn : 1 ≤ n) :
    3 * n ^ 2 ≤ 16 * a (n - 1) := by
  let k := (3 * n + 1) / 4
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hchain := admissible_chain_sum_bound a n k ha hadm hk1 hkn
  have htail := tailSum_le_mul_last ha hkn hn
  have hclosed := chainCardSum_closed k n hkn
  have hle : chainCardSum k n ≤ k * a (n - 1) := by omega
  have hfac : k * (3 * n * (k + 1) + 6) =
      6 * chainCardSum k n + k * ((k + 1) * (2 * k + 1)) := by
    have t1 : k * (3 * n * (k + 1) + 6) = 3 * n * k * (k + 1) + 6 * k := by grind
    have t2 : k * ((k + 1) * (2 * k + 1)) = k * (k + 1) * (2 * k + 1) := by grind
    omega
  have hmul : k * (3 * n * (k + 1) + 6) ≤ k * (6 * a (n - 1) + (k + 1) * (2 * k + 1)) := by
    have h6 : 6 * (k * a (n - 1)) = k * (6 * a (n - 1)) := by grind
    have h6le : 6 * chainCardSum k n ≤ k * (6 * a (n - 1)) := by omega
    rw [hfac, Nat.mul_add k (6 * a (n - 1)) ((k + 1) * (2 * k + 1))]
    omega
  have hcancel : 3 * n * (k + 1) + 6 ≤ 6 * a (n - 1) + (k + 1) * (2 * k + 1) :=
    Nat.le_of_mul_le_mul_left hmul (by omega : 0 < k)
  have hquad : 9 * n ^ 2 + 8 * ((k + 1) * (2 * k + 1)) ≤ 8 * (3 * n * (k + 1) + 6) := by
    have hnsq : n ^ 2 = n * n := by simp [Nat.pow_succ, Nat.pow_zero]
    rw [hnsq]
    have hq_aux : ∀ q,
        (9 * (4 * q * (4 * q)) + 8 * ((3 * q + 1) * (2 * (3 * q) + 1)) ≤
          8 * (3 * (4 * q) * (3 * q + 1) + 6)) ∧
        (9 * ((4 * q + 1) * (4 * q + 1)) + 8 * ((3 * q + 1 + 1) * (2 * (3 * q + 1) + 1)) ≤
          8 * (3 * (4 * q + 1) * (3 * q + 1 + 1) + 6)) ∧
        (9 * ((4 * q + 2) * (4 * q + 2)) + 8 * ((3 * q + 1 + 1) * (2 * (3 * q + 1) + 1)) ≤
          8 * (3 * (4 * q + 2) * (3 * q + 1 + 1) + 6)) ∧
        (9 * ((4 * q + 3) * (4 * q + 3)) + 8 * ((3 * q + 2 + 1) * (2 * (3 * q + 2) + 1)) ≤
          8 * (3 * (4 * q + 3) * (3 * q + 2 + 1) + 6)) := by
      intro q
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : 9 * (4 * q * (4 * q)) + 8 * ((3 * q + 1) * (2 * (3 * q) + 1)) + (24 * q + 40) =
            8 * (3 * (4 * q) * (3 * q + 1) + 6) := by grind
        omega
      · have : 9 * ((4 * q + 1) * (4 * q + 1)) + 8 * ((3 * q + 1 + 1) * (2 * (3 * q + 1) + 1)) + (24 * q + 39) =
            8 * (3 * (4 * q + 1) * (3 * q + 1 + 1) + 6) := by grind
        omega
      · have : 9 * ((4 * q + 2) * (4 * q + 2)) + 8 * ((3 * q + 1 + 1) * (2 * (3 * q + 1) + 1)) + (24 * q + 60) =
            8 * (3 * (4 * q + 2) * (3 * q + 1 + 1) + 6) := by grind
        omega
      · have : 9 * ((4 * q + 3) * (4 * q + 3)) + 8 * ((3 * q + 2 + 1) * (2 * (3 * q + 2) + 1)) + (24 * q + 63) =
            8 * (3 * (4 * q + 3) * (3 * q + 2 + 1) + 6) := by grind
        omega
    have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have hmod : n % 4 < 4 := Nat.mod_lt n (by decide)
    have hr_cases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hq_aux (n / 4) with ⟨h0, h1, h2, h3⟩
    rcases hr_cases with hr | hr | hr | hr
    · have hk0 : k = 3 * (n / 4) := by omega
      have hn0 : n = 4 * (n / 4) := by omega
      exact hn0 ▸ hk0 ▸ h0
    · have hk1' : k = 3 * (n / 4) + 1 := by omega
      have hn1 : n = 4 * (n / 4) + 1 := by omega
      exact hn1 ▸ hk1' ▸ h1
    · have hk2 : k = 3 * (n / 4) + 1 := by omega
      have hn2 : n = 4 * (n / 4) + 2 := by omega
      exact hn2 ▸ hk2 ▸ h2
    · have hk3 : k = 3 * (n / 4) + 2 := by omega
      have hn3 : n = 4 * (n / 4) + 3 := by omega
      exact hn3 ▸ hk3 ▸ h3
  omega

end Erdos875
