/-!
# Erdős #774 — Pure Lean 4 Formalization (zero external dependencies)

Complete, zero-hypothesis formalization of the greedy coloring arithmetic AND
both scale lower bounds for finite dissociated sets directly from the definition
`IsDissociated` (`erdos-774-proportionately-dissociated/PROOF.md`):

1. `greedy_step_scaled`, `greedy_iter_scaled`, `greedy_zero_of_lt`:
   Exact scaled integer recurrence underlying the sharpened greedy bound
   `χ_d(F) ≤ ⌊ln|F| / ln(1/(1-δ))⌋ + 1`.
2. `dissociated_sum_bound` & `dissociated_max_bound`:
   Directly from `IsDissociated D`, proves `2 ^ D.length - 1 ≤ listSum D` and
   `2 ^ D.length - 1 ≤ D.length * M` (replacing the earlier vacuous hypothesis).
3. `dissociated_sumSq_bound` & `dissociated_max_sq_bound` (Erdős–Moser variance bound):
   Directly from `IsDissociated D`, proves the exact discrete second-moment
   inequality `4 ^ D.length - 1 ≤ 3 * listSumSq D` (tight for powers of 2) and
   `4 ^ D.length - 1 ≤ 3 * D.length * (M * M)`.

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos774

-- ============================================================================
-- Part 1: Scaled Greedy Recurrence
-- ============================================================================

/-- Scaled single greedy step: if `den * d ≥ num * n` and `d ≤ n`, then `den * (n - d) ≤ (den - num) * n`. -/
theorem greedy_step_scaled (n d num den : Nat)
    (hstep : num * n ≤ den * d) (hle : d ≤ n) (hnd : num ≤ den) :
    den * (n - d) ≤ (den - num) * n := by
  have h1 : den * (n - d) + den * d = den * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h2 : (den - num) * n + num * n = den * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hnd]
  omega

/-- Iterated greedy bound: `den^r * f r ≤ (den - num)^r * f 0` for all `r : Nat`. -/
theorem greedy_iter_scaled (f : Nat → Nat) (num den : Nat)
    (hstep : ∀ i, den * f (i + 1) ≤ (den - num) * f i) :
    ∀ r, den ^ r * f r ≤ (den - num) ^ r * f 0 := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := Nat.mul_le_mul_left (den ^ r) (hstep r)
    have h2 := Nat.mul_le_mul_left (den - num) ih
    have hlhs : den ^ (r + 1) * f (r + 1) = den ^ r * (den * f (r + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hmid : den ^ r * ((den - num) * f r) = (den - num) * (den ^ r * f r) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (den ^ r) (den - num), Nat.mul_assoc]
    have hrhs : (den - num) ^ (r + 1) * f 0 = (den - num) * ((den - num) ^ r * f 0) := by
      rw [Nat.pow_succ, Nat.mul_comm ((den - num) ^ r) (den - num), Nat.mul_assoc]
    rw [hlhs, hrhs]
    exact Nat.le_trans h1 (by rw [hmid]; exact h2)

/-- Strict threshold: if `(den - num)^r * f 0 < den^r`, then `f r = 0` (yielding `⌊ln|F|/ln(1/(1-δ))⌋ + 1`). -/
theorem greedy_zero_of_lt (f : Nat → Nat) (num den r : Nat)
    (hstep : ∀ i, den * f (i + 1) ≤ (den - num) * f i)
    (hlt : (den - num) ^ r * f 0 < den ^ r) :
    f r = 0 := by
  have h := greedy_iter_scaled f num den hstep r
  have hlt' : den ^ r * f r < den ^ r := Nat.lt_of_le_of_lt h hlt
  cases hfr : f r with
  | zero => rfl
  | succ m =>
    rw [hfr, Nat.mul_succ] at hlt'
    omega

-- ============================================================================
-- Part 2: Dissociated Sets, Subset Sums, Pigeonhole, and Exact Variance Bound
-- ============================================================================

/-- All `2 ^ D.length` subset sums of a list `D`. -/
def subsetSums : List Nat → List Nat
  | [] => [0]
  | a :: as =>
    let s := subsetSums as
    s ++ s.map (· + a)

/-- A finite list `D` is dissociated iff all `2 ^ D.length` subset sums are distinct. -/
def IsDissociated (D : List Nat) : Prop :=
  (subsetSums D).Nodup

/-- Sum of elements of a list. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Sum of squares of elements of a list. -/
def listSumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + listSumSq xs

/-- Non-decreasing sorted predicate. -/
def Sorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x ≤ y ∧ Sorted (y :: xs)

/-- Strictly increasing sorted predicate. -/
def StrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x < y ∧ StrictSorted (y :: xs)

/-- Insertion into a sorted list. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Insertion sort. -/
def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

/-- Sum of `(y - x)^2` over `y ∈ xs`. -/
def sumSqDiffFrom (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (y - x) * (y - x) + sumSqDiffFrom x ys

/-- Pairwise sum of squared differences `∑_{i < j} (L_j - L_i)^2` for a sorted list. -/
def pairSqDiff : List Nat → Nat
  | [] => 0
  | x :: xs => sumSqDiffFrom x xs + pairSqDiff xs

/-- Sum of `1^2 + 2^2 + ... + m^2`. -/
def sumFirstSq : Nat → Nat
  | 0 => 0
  | m + 1 => sumFirstSq m + (m + 1) * (m + 1)

/-- Sum of `sumFirstSq 0 + ... + sumFirstSq (n - 1)`. -/
def minPairSqDiff : Nat → Nat
  | 0 => 0
  | n + 1 => minPairSqDiff n + sumFirstSq n

-- Basic list sum/length lemmas

private theorem listSum_append (l₁ l₂ : List Nat) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

private theorem listSumSq_append (l₁ l₂ : List Nat) :
    listSumSq (l₁ ++ l₂) = listSumSq l₁ + listSumSq l₂ := by
  induction l₁ with
  | nil => simp [listSumSq]
  | cons x xs ih => simp [listSumSq, ih, Nat.add_assoc]

private theorem listSum_map_add (l : List Nat) (a : Nat) :
    listSum (l.map (· + a)) = listSum l + l.length * a := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem listSumSq_map_add (l : List Nat) (a : Nat) :
    listSumSq (l.map (· + a)) = listSumSq l + 2 * a * listSum l + l.length * (a * a) := by
  induction l with
  | nil => simp [listSumSq, listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSumSq, listSum, List.length_cons, ih]
    have hsq : (x + a) * (x + a) = x * x + 2 * a * x + a * a := by grind
    have hmul1 : 2 * a * (x + listSum xs) = 2 * a * x + 2 * a * listSum xs := Nat.mul_add _ _ _
    have hmul2 : (xs.length + 1) * (a * a) = xs.length * (a * a) + a * a := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem subsetSums_length (D : List Nat) :
    (subsetSums D).length = 2 ^ D.length := by
  induction D with
  | nil => simp [subsetSums]
  | cons a as ih =>
    simp only [subsetSums, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

private theorem subsetSums_le_sum (D : List Nat) :
    ∀ x ∈ subsetSums D, x ≤ listSum D := by
  induction D with
  | nil =>
    intro x hx
    simp only [subsetSums, List.mem_singleton] at hx
    subst hx; simp [listSum]
  | cons a as ih =>
    intro x hx
    simp only [subsetSums, List.mem_append, List.mem_map] at hx
    simp only [listSum]
    rcases hx with hx | ⟨y, hy, rfl⟩
    · have := ih x hx; omega
    · have := ih y hy; omega

private theorem listSum_le_mul_max (D : List Nat) (M : Nat) (hM : ∀ a ∈ D, a ≤ M) :
    listSum D ≤ D.length * M := by
  induction D with
  | nil => simp [listSum]
  | cons a as ih =>
    simp only [listSum, List.length_cons]
    have ha : a ≤ M := hM a (by simp)
    have has : listSum as ≤ as.length * M := ih (fun b hb => hM b (List.mem_cons_of_mem a hb))
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem listSumSq_le_mul_max_sq (D : List Nat) (M : Nat) (hM : ∀ a ∈ D, a ≤ M) :
    listSumSq D ≤ D.length * (M * M) := by
  induction D with
  | nil => simp [listSumSq]
  | cons a as ih =>
    simp only [listSumSq, List.length_cons]
    have ha : a ≤ M := hM a (by simp)
    have hsq : a * a ≤ M * M := Nat.mul_le_mul ha ha
    have has : listSumSq as ≤ as.length * (M * M) :=
      ih (fun b hb => hM b (List.mem_cons_of_mem a hb))
    rw [Nat.add_mul, Nat.one_mul]
    omega

-- Pigeonhole for `[0, hi]`

private theorem nodup_le_bound :
    ∀ (xs : List Nat) (hi : Nat), xs.Nodup → (∀ x ∈ xs, x ≤ hi) →
      xs.length ≤ hi + 1 := by
  intro xs hi
  induction hi generalizing xs with
  | zero =>
    intro hnd hmem
    cases xs with
    | nil => simp
    | cons x rest =>
      have hx := hmem x (by simp)
      cases rest with
      | nil => simp
      | cons y ys =>
        have hy := hmem y (by simp)
        have hne : x ≠ y := by
          intro heq; subst heq; exact (List.nodup_cons.mp hnd).1 (by simp)
        omega
  | succ hi ih =>
    intro hnd hmem
    by_cases hhi : hi + 1 ∈ xs
    · have hnd' : (xs.erase (hi + 1)).Nodup := hnd.erase (hi + 1)
      have hlen : (xs.erase (hi + 1)).length + 1 = xs.length := by
        have h1 := List.length_erase_of_mem hhi
        have hpos : 1 ≤ xs.length := List.length_pos_of_mem hhi
        omega
      have hmem' : ∀ x ∈ xs.erase (hi + 1), x ≤ hi := by
        intro x hx
        have hsub := List.mem_of_mem_erase hx
        have hne : x ≠ hi + 1 := by
          intro heq; subst heq
          exact List.Nodup.not_mem_erase hnd hx
        have hb := hmem x hsub
        omega
      have hrec := ih (xs.erase (hi + 1)) hnd' hmem'
      omega
    · have hmem' : ∀ x ∈ xs, x ≤ hi := by
        intro x hx
        have hb := hmem x hx
        have hne : x ≠ hi + 1 := fun heq => hhi (heq ▸ hx)
        omega
      have hrec := ih xs hnd hmem'
      omega

/-- **Theorem 2a (Zero-hypothesis Pigeonhole Scale Bound)**:
    Every dissociated list `D` satisfies `2 ^ D.length - 1 ≤ listSum D`. -/
theorem dissociated_sum_bound (D : List Nat) (hD : IsDissociated D) :
    2 ^ D.length - 1 ≤ listSum D := by
  have hpig := nodup_le_bound (subsetSums D) (listSum D) hD (subsetSums_le_sum D)
  rw [subsetSums_length] at hpig
  omega

/-- **Theorem 2b (Zero-hypothesis Max Scale Bound)**:
    Every dissociated list `D` with all elements `≤ M` satisfies `2 ^ D.length - 1 ≤ D.length * M`. -/
theorem dissociated_max_bound (D : List Nat) (M : Nat)
    (hD : IsDissociated D) (hM : ∀ a ∈ D, a ≤ M) :
    2 ^ D.length - 1 ≤ D.length * M := by
  have h1 := dissociated_sum_bound D hD
  have h2 := listSum_le_mul_max D M hM
  omega

-- ============================================================================
-- Part 3: Insertion Sort and Exact Variance Identity (`4^d - 1 ≤ 3 * ∑ a^2`)
-- ============================================================================

private theorem insertSorted_length (x : Nat) (l : List Nat) :
    (insertSorted x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split <;> simp [ih]

private theorem insertSorted_mem (x z : Nat) (l : List Nat) :
    z ∈ insertSorted x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem insertSorted_sum (x : Nat) (l : List Nat) :
    listSum (insertSorted x l) = x + listSum l := by
  induction l with
  | nil => simp [insertSorted, listSum]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [listSum]
    · simp only [listSum, ih]; omega

private theorem insertSorted_sumSq (x : Nat) (l : List Nat) :
    listSumSq (insertSorted x l) = x * x + listSumSq l := by
  induction l with
  | nil => simp [insertSorted, listSumSq]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [listSumSq]
    · simp only [listSumSq, ih]; omega

private theorem insertSorted_sorted (x : Nat) (l : List Nat) (hl : Sorted l) :
    Sorted (insertSorted x l) := by
  induction l with
  | nil => simp [insertSorted, Sorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · rename_i hxy
      exact ⟨hxy, hl⟩
    · rename_i hxy
      cases ys with
      | nil =>
        simp only [insertSorted, Sorted]
        exact ⟨by omega, trivial⟩
      | cons z zs =>
        simp only [Sorted] at hl
        have hrec := ih hl.2
        simp only [insertSorted] at hrec ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte] at hrec ⊢
          exact ⟨by omega, hrec⟩
        · simp only [hxz, ↓reduceIte] at hrec ⊢
          exact ⟨hl.1, hrec⟩

private theorem insertSorted_nodup (x : Nat) (l : List Nat) (hx : x ∉ l) (hl : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    simp only [List.mem_cons, not_or] at hx
    simp only [insertSorted]
    split
    · rw [List.nodup_cons]
      refine ⟨?_, List.nodup_cons.mpr hl⟩
      simp [hx.1, hx.2]
    · rw [List.nodup_cons]
      refine ⟨?_, ih hx.2 hl.2⟩
      rw [insertSorted_mem]
      intro h
      rcases h with rfl | hy
      · exact hx.1 rfl
      · exact hl.1 hy

private theorem sortList_length (l : List Nat) : (sortList l).length = l.length := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, insertSorted_length, ih]

private theorem sortList_sum (l : List Nat) : listSum (sortList l) = listSum l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, insertSorted_sum, listSum, ih]

private theorem sortList_sumSq (l : List Nat) : listSumSq (sortList l) = listSumSq l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, insertSorted_sumSq, listSumSq, ih]

private theorem sortList_sorted (l : List Nat) : Sorted (sortList l) := by
  induction l with
  | nil => simp [sortList, Sorted]
  | cons x xs ih => exact insertSorted_sorted x (sortList xs) ih

private theorem sortList_mem (z : Nat) (l : List Nat) : z ∈ sortList l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, insertSorted_mem, ih]

private theorem sortList_nodup (l : List Nat) (hl : l.Nodup) : (sortList l).Nodup := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    apply insertSorted_nodup x (sortList xs)
    · rw [sortList_mem]; exact hl.1
    · exact ih hl.2

private theorem sorted_nodup_to_strictSorted (l : List Nat) (hs : Sorted l) (hnd : l.Nodup) :
    StrictSorted l := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      simp only [Sorted] at hs
      simp only [StrictSorted]
      have hne : x ≠ y := fun h => hnd.1 (h ▸ by simp)
      exact ⟨by omega, ih hs.2 hnd.2⟩

private theorem sorted_le_of_mem {x : Nat} {xs : List Nat} (h : Sorted (x :: xs)) :
    ∀ y ∈ xs, x ≤ y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    simp only [Sorted] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact Nat.le_trans h.1 (ih h.2 y hy')

/-- Pure `Nat` expansion of `∑_{y ∈ xs} (y - x)^2` when `∀ y ∈ xs, x ≤ y`. -/
private theorem sumSqDiffFrom_expand (x : Nat) (xs : List Nat) (hle : ∀ y ∈ xs, x ≤ y) :
    sumSqDiffFrom x xs + 2 * x * listSum xs = listSumSq xs + xs.length * (x * x) := by
  induction xs with
  | nil => simp [sumSqDiffFrom, listSum, listSumSq]
  | cons y ys ih =>
    have hxy : x ≤ y := hle y (by simp)
    have hrec := ih (fun z hz => hle z (List.mem_cons_of_mem y hz))
    simp only [sumSqDiffFrom, listSum, listSumSq, List.length_cons]
    have hsq : (y - x) * (y - x) + 2 * x * y = y * y + x * x := by
      have h1 : (y - x) + x = y := Nat.sub_add_cancel hxy
      have h2 : ((y - x) + x) * ((y - x) + x) = y * y := by rw [h1]
      grind
    have hmul1 : 2 * x * (y + listSum ys) = 2 * x * y + 2 * x * listSum ys := Nat.mul_add _ _ _
    have hmul2 : (ys.length + 1) * (x * x) = ys.length * (x * x) + x * x := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Exact pure-`Nat` Lagrange variance identity for any sorted list `l`. -/
private theorem variance_eq_pairSqDiff (l : List Nat) (hl : Sorted l) :
    l.length * listSumSq l = listSum l * listSum l + pairSqDiff l := by
  induction l with
  | nil => simp [listSum, listSumSq, pairSqDiff]
  | cons x xs ih =>
    have htail : Sorted xs := by
      cases xs with
      | nil => trivial
      | cons _ _ => exact hl.2
    have hrec := ih htail
    have hexp := sumSqDiffFrom_expand x xs (sorted_le_of_mem hl)
    simp only [List.length_cons, listSumSq, listSum, pairSqDiff]
    have h1 : (xs.length + 1) * (x * x + listSumSq xs) =
        xs.length * (x * x) + xs.length * listSumSq xs + x * x + listSumSq xs := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    have h2 : (x + listSum xs) * (x + listSum xs) =
        x * x + 2 * x * listSum xs + listSum xs * listSum xs := by grind
    omega

/-- Strict monotonicity lower bound: for `StrictSorted (x :: xs)`, `sumSqDiffFrom x xs ≥ sumFirstSq xs.length`. -/
private theorem sumSqDiffFrom_ge_sumFirstSq :
    ∀ (xs : List Nat) (x : Nat), StrictSorted (x :: xs) →
      sumFirstSq xs.length ≤ sumSqDiffFrom x xs := by
  -- Generalize with a gap parameter `g ≥ 1`: if every element satisfies `y ≥ x + g + idx`
  have hgen : ∀ (xs : List Nat) (x g : Nat), 1 ≤ g →
      StrictSorted xs → (∀ y ∈ xs, x + g ≤ y) →
      sumFirstSq (xs.length + g - 1) - sumFirstSq (g - 1) ≤ sumSqDiffFrom x xs := by
    intro xs
    induction xs with
    | nil =>
      intro x g _ _ _
      simp [sumSqDiffFrom]
    | cons y ys ih =>
      intro x g hg hss hge
      have htail : StrictSorted ys := by
        cases ys with
        | nil => trivial
        | cons _ _ => exact hss.2
      have hxy : x + g ≤ y := hge y (by simp)
      have hge_ys : ∀ z ∈ ys, x + (g + 1) ≤ z := by
        intro z hz
        cases ys with
        | nil => cases hz
        | cons w ws =>
          have hlt : y < z := by
            have aux : ∀ (a : Nat) (l : List Nat), StrictSorted (a :: l) → ∀ u ∈ l, a < u := by
              intro a l
              induction l generalizing a with
              | nil => intro _ u hu; cases hu
              | cons b bs ihb =>
                intro hs u hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact hs.1
                · exact Nat.lt_trans hs.1 (ihb b hs.2 u hu')
            exact aux y (w :: ws) hss z hz
          omega
      have hrec := ih x (g + 1) (by omega) htail hge_ys
      simp only [sumSqDiffFrom, List.length_cons]
      have hsq : g * g ≤ (y - x) * (y - x) := Nat.mul_le_mul (by omega) (by omega)
      cases g with
      | zero => omega
      | succ g' =>
        have hmono : sumFirstSq g' ≤ sumFirstSq (ys.length + (g' + 1)) := by
          have aux : ∀ a b, a ≤ b → sumFirstSq a ≤ sumFirstSq b := by
            intro a b hab
            induction b with
            | zero =>
              have : a = 0 := by omega
              subst this; exact Nat.le_refl _
            | succ b ihb =>
              by_cases h : a = b + 1
              · subst h; exact Nat.le_refl _
              · have := ihb (by omega)
                simp only [sumFirstSq]; omega
          exact aux g' (ys.length + (g' + 1)) (by omega)
        have heq1 : ys.length + 1 + (g' + 1) - 1 = ys.length + (g' + 1) := by omega
        have heq2 : ys.length + (g' + 1 + 1) - 1 = ys.length + (g' + 1) := by omega
        have heq3 : g' + 1 + 1 - 1 = g' + 1 := by omega
        have heq4 : g' + 1 - 1 = g' := by omega
        rw [heq2, heq3] at hrec
        rw [heq1, heq4]
        have hsum_step : sumFirstSq (g' + 1) = sumFirstSq g' + (g' + 1) * (g' + 1) := rfl
        omega
  intro xs x hss
  have htail : StrictSorted xs := by
    cases xs with
    | nil => trivial
    | cons _ _ => exact hss.2
  have hge : ∀ y ∈ xs, x + 1 ≤ y := by
    have aux : ∀ (a : Nat) (l : List Nat), StrictSorted (a :: l) → ∀ u ∈ l, a < u := by
      intro a l
      induction l generalizing a with
      | nil => intro _ u hu; cases hu
      | cons b bs ihb =>
        intro hs u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hs.1
        · exact Nat.lt_trans hs.1 (ihb b hs.2 u hu')
    intro y hy
    have := aux x xs hss y hy
    omega
  have h := hgen xs x 1 (by omega) htail hge
  simpa [sumFirstSq] using h

private theorem pairSqDiff_ge_min (l : List Nat) (hss : StrictSorted l) :
    minPairSqDiff l.length ≤ pairSqDiff l := by
  induction l with
  | nil => simp [minPairSqDiff, pairSqDiff]
  | cons x xs ih =>
    have htail : StrictSorted xs := by
      cases xs with
      | nil => trivial
      | cons _ _ => exact hss.2
    have h1 := sumSqDiffFrom_ge_sumFirstSq xs x hss
    have h2 := ih htail
    simp only [List.length_cons, minPairSqDiff, pairSqDiff]
    omega

/-- Exact closed form: `6 * sumFirstSq m = m * (m + 1) * (2 * m + 1)`. -/
private theorem sumFirstSq_closed (m : Nat) :
    6 * sumFirstSq m = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp [sumFirstSq]
  | succ k ih =>
    simp only [sumFirstSq]
    grind

/-- Exact closed form: `12 * minPairSqDiff n + n * n = (n * n) * (n * n)`. -/
private theorem minPairSqDiff_closed (n : Nat) :
    12 * minPairSqDiff n + n * n = (n * n) * (n * n) := by
  induction n with
  | zero => simp [minPairSqDiff]
  | succ k ih =>
    simp only [minPairSqDiff]
    have hsf := sumFirstSq_closed k
    grind

/-- Exact variance identity for `subsetSums D`:
    `4 * (N * ∑ s^2) = 4 * (∑ s)^2 + 4^d * ∑_{a ∈ D} a^2`. -/
private theorem variance_subsetSums (D : List Nat) :
    4 * ((subsetSums D).length * listSumSq (subsetSums D)) =
      4 * (listSum (subsetSums D) * listSum (subsetSums D)) +
        4 ^ D.length * listSumSq D := by
  induction D with
  | nil => simp [subsetSums, listSum, listSumSq]
  | cons a as ih =>
    have hN : (subsetSums as).length = 2 ^ as.length := subsetSums_length as
    have hNsq : (subsetSums as).length * (subsetSums as).length = 4 ^ as.length := by
      rw [hN]
      clear ih hN
      induction as.length with
      | zero => simp
      | succ d ihd =>
        simp only [Nat.pow_succ]
        grind
    simp only [subsetSums, List.length_append, List.length_map, listSum_append,
               listSumSq_append, listSum_map_add, listSumSq_map_add,
               List.length_cons, listSumSq]
    have h4pow : 4 ^ (as.length + 1) = 4 * 4 ^ as.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h4pow]
    grind

/-- **Theorem 2c (Exact Zero-Hypothesis Erdős–Moser Variance Bound)**:
    Every finite dissociated list `D` satisfies `4 ^ D.length - 1 ≤ 3 * listSumSq D`
    (with exact equality for powers of 2 `[1, 2, 4, ..., 2^(d-1)]`). -/
theorem dissociated_sumSq_bound (D : List Nat) (hD : IsDissociated D) :
    4 ^ D.length - 1 ≤ 3 * listSumSq D := by
  let L := sortList (subsetSums D)
  have hlen : L.length = 2 ^ D.length := by rw [sortList_length, subsetSums_length]
  have hsum : listSum L = listSum (subsetSums D) := sortList_sum _
  have hsumSq : listSumSq L = listSumSq (subsetSums D) := sortList_sumSq _
  have hsorted : Sorted L := sortList_sorted _
  have hnd : L.Nodup := sortList_nodup _ hD
  have hss : StrictSorted L := sorted_nodup_to_strictSorted L hsorted hnd
  have hvarL := variance_eq_pairSqDiff L hsorted
  have hvarD := variance_subsetSums D
  have hpair := pairSqDiff_ge_min L hss
  have hmin := minPairSqDiff_closed L.length
  have hNsq : L.length * L.length = 4 ^ D.length := by
    rw [hlen]
    clear hlen hsum hsumSq hsorted hnd hss hvarL hvarD hpair hmin L hD
    induction D.length with
    | zero => simp
    | succ d ihd =>
      simp only [Nat.pow_succ]
      calc 2 ^ d * 2 * (2 ^ d * 2) = (2 ^ d * 2 ^ d) * (2 * 2) := by
            rw [Nat.mul_assoc (2 ^ d) 2, Nat.mul_left_comm 2 (2 ^ d) 2, ← Nat.mul_assoc]
        _ = 4 ^ d * 4 := by rw [ihd]
  -- From hvarL and hvarD: 4 * pairSqDiff L = 4^d * listSumSq D
  have hpairEq : 4 * pairSqDiff L = 4 ^ D.length * listSumSq D := by
    have hLlen : (subsetSums D).length = L.length := by rw [subsetSums_length, hlen]
    rw [hLlen, ← hsum, ← hsumSq] at hvarD
    omega
  -- From hpair and hmin: 4^d * (4^d - 1) ≤ 12 * pairSqDiff L = 3 * 4^d * listSumSq D
  have hpowPos : 0 < 4 ^ D.length := Nat.pos_of_ne_zero (by
    intro h
    have := Nat.one_le_pow D.length 4 (by decide)
    omega)
  have hmul : 4 ^ D.length * (4 ^ D.length - 1) ≤ 4 ^ D.length * (3 * listSumSq D) := by
    have h1 : 4 ^ D.length * (4 ^ D.length - 1) + 4 ^ D.length = 4 ^ D.length * 4 ^ D.length := by
      have hp : 1 ≤ 4 ^ D.length := Nat.one_le_pow D.length 4 (by decide)
      calc 4 ^ D.length * (4 ^ D.length - 1) + 4 ^ D.length
          = 4 ^ D.length * (4 ^ D.length - 1) + 4 ^ D.length * 1 := by rw [Nat.mul_one]
        _ = 4 ^ D.length * ((4 ^ D.length - 1) + 1) := by rw [← Nat.mul_add]
        _ = 4 ^ D.length * 4 ^ D.length := by rw [Nat.sub_add_cancel hp]
    have h2 : 4 ^ D.length * (3 * listSumSq D) = 3 * (4 ^ D.length * listSumSq D) := by
      rw [Nat.mul_left_comm]
    rw [hNsq] at hmin
    omega
  exact Nat.le_of_mul_le_mul_left hmul hpowPos

/-- **Theorem 2d (Exact Variance Max Scale Bound)**:
    Every finite dissociated list `D` with all elements `≤ M` satisfies
    `4 ^ D.length - 1 ≤ 3 * D.length * (M * M)` (i.e., `M ≥ √((4^d - 1) / (3*d))`). -/
theorem dissociated_max_sq_bound (D : List Nat) (M : Nat)
    (hD : IsDissociated D) (hM : ∀ a ∈ D, a ≤ M) :
    4 ^ D.length - 1 ≤ 3 * D.length * (M * M) := by
  have h1 := dissociated_sumSq_bound D hD
  have h2 := listSumSq_le_mul_max_sq D M hM
  have h3 : 3 * (D.length * (M * M)) = 3 * D.length * (M * M) := by rw [← Nat.mul_assoc]
  omega

end Erdos774
