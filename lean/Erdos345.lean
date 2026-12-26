/-!
# Erdős #345 — Pure Lean 4 Formalization (zero external dependencies)

Complete, zero-hypothesis end-to-end formalization of all three lower-bound
theorems for the completeness threshold `T(n^k)` of positive `k`-th powers
directly from `IsThreshold` (`erdos-345-power-completeness/PROOF.md`):

1. `counting_lower_bound`: For every `k ≥ 1`, `m ≥ 1`, and threshold `T ≥ 1`,
   `(m + 1) ^ k + 1 ≤ T + 2 ^ m` (i.e., `T(n^k) ≥ (m + 1)^k - 2^m + 1`).
2. `pow_two_pow_mod_odd` & `pow_two_pow_mod_even`: Pure Lean 4 proof of the
   2-adic `{0, 1}`-modulus theorem for `k = 2^t` (`t ≥ 2`), `q = 2^(t+2) = 4*k`.
3. `zero_one_mod_min_sum_bound`: For ANY `{0, 1}`-modulus `(p, q)` of `k`-th powers,
   proves `¬ IsPowerSubsetSum k (sumCoprimePow p k (q - 1) - q)`, hence
   `IsThreshold k T → sumCoprimePow p k (q - 1) - q + 1 ≤ T`.
4. `anti_mean_modular_counting_bound`: For ANY `{0, 1}`-modulus `(p, q)` of `k`-th
   powers, every `m ≥ 1`, and every residue `r < q`, proves the exact residue-class
   subset count `2^(countDiv p m) * sumBinomMod (countCoprime p m) q r` and deduces
   the arithmetic-progression pigeonhole bound `L + 1 ≤ T + B * q` directly from
   `IsThreshold k T`.

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos345

-- ============================================================================
-- Core Definitions
-- ============================================================================

/-- Strictly increasing list of natural numbers. -/
def StrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x < y ∧ StrictSorted (y :: xs)

/-- Strictly increasing list of positive integers (`≥ 1`). -/
def StrictPosSorted (l : List Nat) : Prop :=
  StrictSorted l ∧ ∀ x ∈ l, 1 ≤ x

/-- Sum of `k`-th powers `∑_{x ∈ l} x^k`. -/
def powSum (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x ^ k + powSum k xs

/-- `n` is representable as a sum of distinct positive `k`-th powers. -/
def IsPowerSubsetSum (k n : Nat) : Prop :=
  ∃ l, StrictPosSorted l ∧ powSum k l = n

/-- `T` is an upper bound on the threshold of completeness `T(n^k)`. -/
def IsThreshold (k T : Nat) : Prop :=
  ∀ n, T ≤ n → IsPowerSubsetSum k n

/-- All `2^m` subset sums of `{1^k, 2^k, ..., m^k}` (head is the empty sum `0`). -/
def powerSubsetSums (k : Nat) : Nat → List Nat
  | 0 => [0]
  | m + 1 =>
    let s := powerSubsetSums k m
    s ++ s.map (· + (m + 1) ^ k)

/-- Nonempty subset sums of `{1^k, 2^k, ..., m^k}` (exact length `2^m - 1`). -/
def nonemptyPowerSubsetSums (k m : Nat) : List Nat :=
  (powerSubsetSums k m).tail

/-- `{0, 1}`-modulus property: `x^k ≡ 0 (mod q)` when `p ∣ x`, and `1 (mod q)` otherwise. -/
def IsZeroOneMod (k p q : Nat) : Prop :=
  2 ≤ p ∧ 2 ≤ q ∧
  (∀ x, x % p = 0 → (x ^ k) % q = 0) ∧
  (∀ x, x % p ≠ 0 → (x ^ k) % q = 1)

-- ============================================================================
-- Part 1: Universal Counting Lower Bound `T(n^k) ≥ (m + 1)^k - 2^m + 1`
-- ============================================================================

private theorem pow_le_pow_left {a b : Nat} (hab : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

private theorem powSum_mem_le (k : Nat) (l : List Nat) (x : Nat) (hx : x ∈ l) :
    x ^ k ≤ powSum k l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [powSum]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih hx'; omega

private theorem powerSubsetSums_length (k m : Nat) :
    (powerSubsetSums k m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [powerSubsetSums, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem powerSubsetSums_head (k m : Nat) :
    ∃ rest, powerSubsetSums k m = 0 :: rest := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    rcases ih with ⟨rest, hrest⟩
    exact ⟨rest ++ (powerSubsetSums k m).map (· + (m + 1) ^ k), by
      simp [powerSubsetSums, hrest]⟩

private theorem nonemptyPowerSubsetSums_length (k m : Nat) :
    (nonemptyPowerSubsetSums k m).length = 2 ^ m - 1 := by
  unfold nonemptyPowerSubsetSums
  rcases powerSubsetSums_head k m with ⟨rest, hrest⟩
  have hlen := powerSubsetSums_length k m
  rw [hrest] at hlen ⊢
  simp only [List.tail_cons, List.length_cons] at hlen ⊢
  omega

/-- Every strictly increasing positive list `l ⊆ {1, ..., m}` has `powSum k l ∈ powerSubsetSums k m`. -/
private theorem powSum_mem_powerSubsetSums (k : Nat) :
    ∀ (m : Nat) (l : List Nat), StrictPosSorted l → (∀ x ∈ l, x ≤ m) →
      powSum k l ∈ powerSubsetSums k m := by
  intro m
  induction m with
  | zero =>
    intro l hl hle
    cases l with
    | nil => simp [powSum, powerSubsetSums]
    | cons x _ =>
      have h1 := hl.2 x (by simp)
      have h2 := hle x (by simp)
      omega
  | succ m ih =>
    intro l hl hle
    simp only [powerSubsetSums, List.mem_append, List.mem_map]
    -- Check if `m + 1` is in `l`; since `l` is strictly sorted and `≤ m + 1`,
    -- if `m + 1 ∈ l`, it can only be the LAST element!
    -- Even simpler: prove by splitting `l` with `l.filter (· ≤ m)`!
    by_cases hm : m + 1 ∈ l
    · right
      let l' := l.filter (fun x => decide (x ≤ m))
      have hss' : StrictSorted l' := by
        have hlt_all : ∀ a xs, StrictSorted (a :: xs) → ∀ y ∈ xs, a < y := by
          intro a xs
          induction xs generalizing a with
          | nil => intro _ y hy; cases hy
          | cons b bs ihb =>
            intro hs y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hs.1
            · exact Nat.lt_trans hs.1 (ihb b hs.2 y hy')
        have aux : ∀ xs, StrictSorted xs → StrictSorted (xs.filter (fun x => decide (x ≤ m))) := by
          intro xs
          induction xs with
          | nil => intro _; trivial
          | cons a as iha =>
            intro hs
            have htail : StrictSorted as := by
              cases as with
              | nil => trivial
              | cons _ _ => exact hs.2
            simp only [List.filter_cons]
            cases decide (a ≤ m)
            · exact iha htail
            · have hrec := iha htail
              cases hf : as.filter (fun x => decide (x ≤ m)) with
              | nil => trivial
              | cons b bs =>
                rw [hf] at hrec
                have hb : b ∈ as := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).1
                exact ⟨hlt_all a as hs b hb, hrec⟩
        exact aux l hl.1
      have hpos' : ∀ x ∈ l', 1 ≤ x := fun x hx => hl.2 x (List.mem_filter.mp hx).1
      have hle' : ∀ x ∈ l', x ≤ m := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have hsum : powSum k l = powSum k l' + (m + 1) ^ k := by
        -- Since `l` is strictly sorted, `m + 1` occurs at most once (in fact exactly once)
        have hnd : l.Nodup := by
          have aux : ∀ xs, StrictSorted xs → xs.Nodup := by
            intro xs
            induction xs with
            | nil => intro _; simp
            | cons a as iha =>
              intro hs
              have htail : StrictSorted as := by
                cases as with
                | nil => trivial
                | cons _ _ => exact hs.2
              rw [List.nodup_cons]
              refine ⟨?_, iha htail⟩
              intro ha
              have hlt : ∀ u vs, StrictSorted (u :: vs) → ∀ y ∈ vs, u < y := by
                intro u vs
                induction vs generalizing u with
                | nil => intro _ y hy; cases hy
                | cons v ws ihv =>
                  intro h0 y hy
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact h0.1
                  · exact Nat.lt_trans h0.1 (ihv v h0.2 y hy')
              have := hlt a as hs a ha
              omega
          exact aux l hl.1
        have hsplit : ∀ xs, xs.Nodup → (∀ x ∈ xs, x ≤ m + 1) → m + 1 ∈ xs →
            powSum k xs = powSum k (xs.filter (fun x => decide (x ≤ m))) + (m + 1) ^ k := by
          intro xs
          induction xs with
          | nil => intro _ _ h; cases h
          | cons a as iha =>
            intro hxs hle_xs hmem_xs
            rw [List.nodup_cons] at hxs
            simp only [powSum, List.filter_cons]
            rcases List.mem_cons.mp hmem_xs with rfl | hmem'
            · have hfalse : decide (m + 1 ≤ m) = false := decide_eq_false (by omega)
              rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hfilt_eq : as.filter (fun x => decide (x ≤ m)) = as := by
                have aux : ∀ (ys : List Nat), (∀ y ∈ ys, y ≤ m) → ys.filter (fun x => decide (x ≤ m)) = ys := by
                  intro ys hys
                  induction ys with
                  | nil => rfl
                  | cons u us ihu =>
                    simp only [List.filter_cons, decide_eq_true (hys u (by simp)), ↓reduceIte,
                               ihu (fun v hv => hys v (List.mem_cons_of_mem u hv))]
                apply aux
                intro y hy
                have h1 := hle_xs y (List.mem_cons_of_mem (m + 1) hy)
                have h2 : y ≠ m + 1 := fun heq => hxs.1 (heq ▸ hy)
                omega
              rw [hfilt_eq]; omega
            · have hne : a ≠ m + 1 := fun heq => hxs.1 (heq ▸ hmem')
              have hale : a ≤ m := by have := hle_xs a (by simp); omega
              rw [decide_eq_true hale]; simp only [↓reduceIte, powSum]
              have hrec := iha hxs.2 (fun y hy => hle_xs y (List.mem_cons_of_mem a hy)) hmem'
              omega
        exact hsplit l hnd hle hm
      exact ⟨powSum k l', ih l' ⟨hss', hpos'⟩ hle', hsum.symm⟩
    · left
      have hle' : ∀ x ∈ l, x ≤ m := by
        intro x hx
        have h1 := hle x hx
        have hne : x ≠ m + 1 := fun heq => hm (heq ▸ hx)
        omega
      exact ih l hl hle'

/-- Pure Lean 4 list-covering pigeonhole: if every `x` in a `Nodup` list `A` belongs to `B`,
    then `A.length ≤ B.length`. -/
theorem nodup_subset_length :
    ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro _ _ _; simp
  | cons a as ih =>
    intro B hnd hsub
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (by simp)
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hxB : x ∈ B := hsub x (List.mem_cons_of_mem a hx)
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr hxB
    have hrec := ih (B.erase a) hnd.2 hsub'
    have hlen := List.length_erase_of_mem haB
    have hpos : 1 ≤ B.length := List.length_pos_of_mem haB
    simp only [List.length_cons]
    omega

/-- Arithmetic progression `[start, start + step, ..., start + (len - 1) * step]`. -/
def apList (start step : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => start :: apList (start + step) step len

private theorem apList_length (start step len : Nat) : (apList start step len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ m ih => simp [apList, ih]

private theorem mem_apList {start step len x : Nat} :
    x ∈ apList start step len ↔ ∃ j, j < len ∧ x = start + j * step := by
  induction len generalizing start with
  | zero => simp [apList]
  | succ m ih =>
    simp only [apList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨j + 1, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => exact Or.inl (by simp)
      | succ j' =>
        right
        exact ⟨j', by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩

private theorem apList_nodup (start step len : Nat) (hstep : 1 ≤ step) :
    (apList start step len).Nodup := by
  induction len generalizing start with
  | zero => simp [apList]
  | succ m ih =>
    simp only [apList, List.nodup_cons]
    refine ⟨?_, ih (start + step)⟩
    intro hmem
    rcases mem_apList.mp hmem with ⟨j, _, heq⟩
    omega

/-- **Theorem 1 (Universal Counting Lower Bound)**:
    For every `k`, `m`, and threshold `T ≥ 1`,
    `(m + 1) ^ k + 1 ≤ T + 2 ^ m` (i.e., `T(n^k) ≥ (m + 1)^k - 2^m + 1`). -/
theorem counting_lower_bound (k m T : Nat) (hT1 : 1 ≤ T)
    (hth : IsThreshold k T) :
    (m + 1) ^ k + 1 ≤ T + 2 ^ m := by
  by_cases hle : (m + 1) ^ k ≤ T
  · have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  · let A := apList T 1 ((m + 1) ^ k - T)
    have hAnd : A.Nodup := apList_nodup T 1 ((m + 1) ^ k - T) (by decide)
    have hsub : ∀ x ∈ A, x ∈ nonemptyPowerSubsetSums k m := by
      intro x hx
      rcases mem_apList.mp hx with ⟨j, hj, rfl⟩
      have hxT : T ≤ T + j * 1 := by omega
      have hxlt : T + j * 1 < (m + 1) ^ k := by omega
      rcases hth (T + j * 1) hxT with ⟨l, hl, hsum⟩
      have hle_m : ∀ y ∈ l, y ≤ m := by
        intro y hy
        by_cases hgt : y ≤ m
        · exact hgt
        · have hy_ge : m + 1 ≤ y := by omega
          have hpow : (m + 1) ^ k ≤ y ^ k := pow_le_pow_left hy_ge k
          have hmem := powSum_mem_le k l y hy
          omega
      have hmem_all := powSum_mem_powerSubsetSums k m l hl hle_m
      rw [hsum] at hmem_all
      unfold nonemptyPowerSubsetSums
      rcases powerSubsetSums_head k m with ⟨rest, hrest⟩
      rw [hrest] at hmem_all ⊢
      simp only [List.tail_cons]
      rcases List.mem_cons.mp hmem_all with hzero | hrest_mem
      · omega
      · exact hrest_mem
    have hpig := nodup_subset_length A (nonemptyPowerSubsetSums k m) hAnd hsub
    rw [apList_length, nonemptyPowerSubsetSums_length] at hpig
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega

-- ============================================================================
-- Part 2: Pure Lean 4 Proof of the 2-adic {0, 1}-Modulus Theorem for k = 2^t
-- ============================================================================

private theorem add_two_le_pow_two : ∀ t, 2 ≤ t → t + 2 ≤ 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases h2 : k = 1
    · subst h2; decide
    · have hk : 2 ≤ k := by omega
      have hih := ih hk
      rw [Nat.pow_succ]; omega

/-- For every `t ≥ 1` and odd `n`, `n ^ (2^t) ≡ 1 (mod 2^(t+2))`. -/
theorem pow_two_pow_mod_odd (t n : Nat) (ht : 1 ≤ t) (hodd : n % 2 = 1) :
    (n ^ (2 ^ t)) % (2 ^ (t + 2)) = 1 := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases h1 : k = 0
    · subst h1
      -- Base case t = 1: n^2 % 8 = 1 for odd n
      have hdiv : n = 2 * (n / 2) + 1 := by omega
      let a := n / 2
      have hdiv' : n = 2 * a + 1 := hdiv
      have hsq : n ^ 2 = 4 * (a * (a + 1)) + 1 := by
        have : n ^ 2 = n * n := by simp [Nat.pow_succ, Nat.pow_zero]
        rw [this, hdiv']; grind
      have heven : 2 ∣ a * (a + 1) := by
        by_cases ha : a % 2 = 0
        · refine ⟨(a / 2) * (a + 1), ?_⟩
          have h2a : a = 2 * (a / 2) := by omega
          calc a * (a + 1) = (2 * (a / 2)) * (a + 1) := congrArg (· * (a + 1)) h2a
            _ = 2 * ((a / 2) * (a + 1)) := Nat.mul_assoc _ _ _
        · refine ⟨a * ((a + 1) / 2), ?_⟩
          have h2a : a + 1 = 2 * ((a + 1) / 2) := by omega
          calc a * (a + 1) = a * (2 * ((a + 1) / 2)) := congrArg (a * ·) h2a
            _ = 2 * (a * ((a + 1) / 2)) := Nat.mul_left_comm _ _ _
      rcases heven with ⟨c, hc⟩
      have h8 : n ^ 2 = 8 * c + 1 := by rw [hsq, hc]; omega
      simp only [Nat.zero_add, Nat.pow_one]
      rw [h8]; omega
    · have hk : 1 ≤ k := by omega
      have hih := ih hk
      let M := 2 ^ (k + 2)
      let x := n ^ (2 ^ k)
      have hM : x % M = 1 := hih
      have hdiv : x = M * (x / M) + 1 := by
        have := Nat.div_add_mod x M
        omega
      have hpow_step : n ^ (2 ^ (k + 1)) = x * x := by
        show n ^ (2 ^ (k + 1)) = n ^ (2 ^ k) * n ^ (2 ^ k)
        rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
      have hM2 : 2 ^ (k + 1 + 2) = 2 * M := by
        show 2 ^ (k + 3) = 2 * 2 ^ (k + 2)
        rw [Nat.pow_succ, Nat.mul_comm]
      have hMeven : 2 ∣ M := by
        have : k + 2 = (k + 1) + 1 := rfl
        exact ⟨2 ^ (k + 1), by show 2 ^ (k + 2) = 2 * 2 ^ (k + 1); rw [Nat.pow_succ, Nat.mul_comm]⟩
      rcases hMeven with ⟨Mhalf, hMhalf⟩
      rw [hpow_step, hM2]
      have hexp : x * x = (2 * M) * (Mhalf * (x / M) * (x / M) + (x / M)) + 1 := by
        rw [hdiv]
        have : M = 2 * Mhalf := hMhalf
        grind
      rw [hexp]
      have hMpos : 1 < 2 * M := by
        have : 1 ≤ M := Nat.one_le_pow (k + 2) 2 (by decide)
        have : 4 ≤ M := by
          have h1 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          exact h1
        omega
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hMpos]

/-- For every `t ≥ 2` and even `n`, `n ^ (2^t) ≡ 0 (mod 2^(t+2))`. -/
theorem pow_two_pow_mod_even (t n : Nat) (ht : 2 ≤ t) (heven : n % 2 = 0) :
    (n ^ (2 ^ t)) % (2 ^ (t + 2)) = 0 := by
  have hn : n = 2 * (n / 2) := by omega
  have hle := add_two_le_pow_two t ht
  have hpow : n ^ (2 ^ t) = 2 ^ (2 ^ t) * (n / 2) ^ (2 ^ t) := by
    calc n ^ (2 ^ t) = (2 * (n / 2)) ^ (2 ^ t) := by conv => lhs; rw [hn]
      _ = 2 ^ (2 ^ t) * (n / 2) ^ (2 ^ t) := Nat.mul_pow 2 (n / 2) (2 ^ t)
  have hdvd : 2 ^ (t + 2) ∣ 2 ^ (2 ^ t) := by
    refine ⟨2 ^ (2 ^ t - (t + 2)), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
  rcases hdvd with ⟨c, hc⟩
  rw [hpow, hc, Nat.mul_assoc, Nat.mul_mod_right]

/-- Combined 2-adic `{0, 1}`-modulus theorem: `IsZeroOneMod (2^t) 2 (2^(t+2))` for all `t ≥ 2`. -/
theorem isZeroOneMod_pow2 (t : Nat) (ht : 2 ≤ t) :
    IsZeroOneMod (2 ^ t) 2 (2 ^ (t + 2)) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have : 2 ^ 2 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro x hx; exact pow_two_pow_mod_even t x ht hx
  · intro x hx; exact pow_two_pow_mod_odd t x (by omega) (by omega)

-- ============================================================================
-- Part 3: Exact {0, 1}-Modulus Minimum-Sum Obstruction (Theorem 2)
-- ============================================================================

/-- Lists the first `cnt` positive integers `≥ start` not divisible by `p`. -/
def coprimeListFrom (p start : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _, 0 => []
  | cnt + 1, fuel + 1 =>
    if start % p != 0 then start :: coprimeListFrom p (start + 1) cnt fuel
    else coprimeListFrom p (start + 1) (cnt + 1) fuel

/-- First `cnt` positive integers coprime to `p` (`p ≥ 2`; fuel `p * cnt + 1` always suffices). -/
def firstCoprimes (p cnt : Nat) : List Nat :=
  coprimeListFrom p 1 cnt (p * cnt + 1)

/-- Minimum sum of `cnt` distinct positive `k`-th powers coprime to `p`. -/
def minCoprimePowSum (p k cnt : Nat) : Nat :=
  powSum k (firstCoprimes p cnt)

private theorem powSum_mod_eq_coprime_count {k p q : Nat} (hzm : IsZeroOneMod k p q) :
    ∀ l : List Nat, powSum k l % q = (l.filter (fun x => decide (x % p ≠ 0))).length % q := by
  intro l
  induction l with
  | nil => simp [powSum]
  | cons x xs ih =>
    simp only [powSum, List.filter_cons]
    by_cases hxp : x % p = 0
    · have h0 : (x ^ k) % q = 0 := hzm.2.2.1 x hxp
      have hf : decide (x % p ≠ 0) = false := decide_eq_false (by omega)
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, ih]
    · have h1 : (x ^ k) % q = 1 := hzm.2.2.2 x hxp
      have ht : decide (x % p ≠ 0) = true := decide_eq_true hxp
      rw [ht]; simp only [↓reduceIte, List.length_cons]
      rw [Nat.add_mod, h1, ih]
      have : (1 + (xs.filter (fun x => decide (x % p ≠ 0))).length % q) % q =
          ((xs.filter (fun x => decide (x % p ≠ 0))).length + 1) % q := by
        rw [Nat.add_comm 1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact this

/-- Every strictly increasing list of `cnt` integers `≥ start` not divisible by `p`
    dominates `coprimeListFrom p start cnt fuel` elementwise (hence in `powSum`). -/
private theorem powSum_ge_coprimeListFrom (p k : Nat) :
    ∀ (fuel cnt start : Nat) (l : List Nat),
      StrictSorted l → (∀ x ∈ l, start ≤ x ∧ x % p ≠ 0) → cnt ≤ l.length →
      powSum k (coprimeListFrom p start cnt fuel) ≤ powSum k l := by
  intro fuel
  induction fuel with
  | zero =>
    intro cnt start l _ _ _
    cases cnt <;> simp [coprimeListFrom, powSum]
  | succ f ih =>
    intro cnt start l hss hmem hlen
    cases cnt with
    | zero => simp [coprimeListFrom, powSum]
    | succ c =>
      simp only [coprimeListFrom]
      by_cases hsp : start % p = 0
      · have hf : (start % p != 0) = false := by simp [hsp]
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hmem' : ∀ x ∈ l, start + 1 ≤ x ∧ x % p ≠ 0 := by
          intro x hx
          have h := hmem x hx
          have hne : x ≠ start := fun heq => h.2 (heq ▸ hsp)
          exact ⟨by omega, h.2⟩
        exact ih (c + 1) (start + 1) l hss hmem' hlen
      · have ht : (start % p != 0) = true := by simp [hsp]
        rw [ht]; simp only [↓reduceIte]
        cases l with
        | nil => simp at hlen
        | cons x xs =>
          simp only [powSum, List.length_cons] at hlen ⊢
          have hx := hmem x (by simp)
          have htail : StrictSorted xs := by
            cases xs with
            | nil => trivial
            | cons _ _ => exact hss.2
          have hgt : ∀ y ∈ xs, start + 1 ≤ y ∧ y % p ≠ 0 := by
            have aux : ∀ u vs, StrictSorted (u :: vs) → ∀ y ∈ vs, u < y := by
              intro u vs
              induction vs generalizing u with
              | nil => intro _ y hy; cases hy
              | cons v ws ihv =>
                intro hs y hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact hs.1
                · exact Nat.lt_trans hs.1 (ihv v hs.2 y hy')
            intro y hy
            have hy_lt := aux x xs hss y hy
            exact ⟨by omega, (hmem y (List.mem_cons_of_mem x hy)).2⟩
          have h1 : start ^ k ≤ x ^ k := pow_le_pow_left hx.1 k
          have h2 := ih c (start + 1) xs htail hgt (by omega)
          omega

private theorem powSum_filter_le (k : Nat) (pred : Nat → Bool) (l : List Nat) :
    powSum k (l.filter pred) ≤ powSum k l := by
  induction l with
  | nil => simp [powSum]
  | cons x xs ih =>
    simp only [List.filter_cons, powSum]
    cases pred x <;> simp [powSum] <;> omega

private theorem filter_strictSorted_345 (pred : Nat → Bool) (l : List Nat) (h : StrictSorted l) :
    StrictSorted (l.filter pred) := by
  have hlt_all : ∀ a xs, StrictSorted (a :: xs) → ∀ y ∈ xs, a < y := by
    intro a xs
    induction xs generalizing a with
    | nil => intro _ y hy; cases hy
    | cons b bs ihb =>
      intro hs y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hs.1
      · exact Nat.lt_trans hs.1 (ihb b hs.2 y hy')
  induction l with
  | nil => trivial
  | cons x xs ih =>
    have htail : StrictSorted xs := by
      cases xs with
      | nil => trivial
      | cons _ _ => exact h.2
    simp only [List.filter_cons]
    cases pred x
    · exact ih htail
    · have hrec := ih htail
      cases hf : xs.filter pred with
      | nil => trivial
      | cons y ys =>
        rw [hf] at hrec
        have hy : y ∈ xs := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).1
        exact ⟨hlt_all x xs h y hy, hrec⟩

private theorem coprimeListFrom_props (p : Nat) (hp : 2 ≤ p) :
    ∀ (cnt start fuel : Nat), p * cnt ≤ fuel →
      (coprimeListFrom p start cnt fuel).length = cnt ∧
      ∀ x ∈ coprimeListFrom p start cnt fuel, x % p ≠ 0 := by
  intro cnt
  induction cnt with
  | zero =>
    intro start fuel _
    simp [coprimeListFrom]
  | succ c ih =>
    -- Prove that among `p` consecutive integers starting at `start`, at least one is not divisible by `p`
    intro start fuel hfuel
    -- Case split on whether `start % p = 0`:
    cases fuel with
    | zero =>
      have : 2 * (c + 1) ≤ p * (c + 1) := Nat.mul_le_mul_right (c + 1) hp
      omega
    | succ f =>
      simp only [coprimeListFrom]
      by_cases hsp : start % p = 0
      · have hf : (start % p != 0) = false := by simp [hsp]
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Then `(start + 1) % p = 1 ≠ 0` since `p ≥ 2`!
        have hsp1 : (start + 1) % p ≠ 0 := by
          have : (start + 1) % p = (start % p + 1) % p := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
          rw [hsp, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < p)] at this
          omega
        cases f with
        | zero =>
          have : 2 * (c + 1) ≤ p * (c + 1) := Nat.mul_le_mul_right (c + 1) hp
          omega
        | succ f' =>
          simp only [coprimeListFrom]
          have ht : ((start + 1) % p != 0) = true := by simp [hsp1]
          rw [ht]; simp only [↓reduceIte]
          have hrem : p * c ≤ f' := by
            have : p * (c + 1) = p * c + p := by rw [Nat.mul_add, Nat.mul_one]
            omega
          have hrec := ih (start + 2) f' hrem
          refine ⟨by simp [hrec.1], ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hsp1
          · exact hrec.2 x hx'
      · have ht : (start % p != 0) = true := by simp [hsp]
        rw [ht]; simp only [↓reduceIte]
        have hrem : p * c ≤ f := by
          have : p * (c + 1) = p * c + p := by rw [Nat.mul_add, Nat.mul_one]
          omega
        have hrec := ih (start + 1) f hrem
        refine ⟨by simp [hrec.1], ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hsp
        · exact hrec.2 x hx'

/-- **Theorem 2 (Exact `{0, 1}`-Modulus Minimum-Sum Obstruction)**:
    Under `IsZeroOneMod k p q`, if `q ≤ minCoprimePowSum p k (q - 1)`, then
    `minCoprimePowSum p k (q - 1) - q` is NOT a sum of distinct positive `k`-th powers,
    so every threshold `T` satisfies `minCoprimePowSum p k (q - 1) - q + 1 ≤ T`. -/
theorem zero_one_mod_not_sum (k p q : Nat) (hzm : IsZeroOneMod k p q)
    (hge : q ≤ minCoprimePowSum p k (q - 1)) :
    ¬ IsPowerSubsetSum k (minCoprimePowSum p k (q - 1) - q) := by
  intro ⟨l, hl, hsum⟩
  let S := minCoprimePowSum p k (q - 1)
  have hSmod : S % q = q - 1 := by
    have hprops := coprimeListFrom_props p hzm.1 (q - 1) 1 (p * (q - 1) + 1) (by omega)
    have hm := powSum_mod_eq_coprime_count hzm (firstCoprimes p (q - 1))
    have hfilt : (firstCoprimes p (q - 1)).filter (fun x => decide (x % p ≠ 0)) =
        firstCoprimes p (q - 1) := by
      have aux : ∀ (ys : List Nat), (∀ y ∈ ys, y % p ≠ 0) → ys.filter (fun x => decide (x % p ≠ 0)) = ys := by
        intro ys hys
        induction ys with
        | nil => rfl
        | cons u us ihu =>
          simp only [List.filter_cons, decide_eq_true (hys u (by simp)), ↓reduceIte,
                     ihu (fun v hv => hys v (List.mem_cons_of_mem u hv))]
      exact aux _ hprops.2
    rw [hfilt] at hm
    change S % q = (coprimeListFrom p 1 (q - 1) (p * (q - 1) + 1)).length % q at hm
    rw [hprops.1] at hm
    have hlt : q - 1 < q := by have := hzm.2.1; omega
    rw [Nat.mod_eq_of_lt hlt] at hm
    exact hm
  have hXmod : (S - q) % q = q - 1 := by
    have h1 : (S - q) + q = S := Nat.sub_add_cancel hge
    have h2 : ((S - q) + q) % q = (S - q) % q := Nat.add_mod_right (S - q) q
    rw [← h2, h1]; exact hSmod
  have hlmod := powSum_mod_eq_coprime_count hzm l
  rw [hsum, hXmod] at hlmod
  let lcop := l.filter (fun x => decide (x % p ≠ 0))
  have hlmod' : q - 1 = lcop.length % q := hlmod
  have hlen_ge : q - 1 ≤ lcop.length := by
    have : lcop.length % q ≤ lcop.length := Nat.mod_le lcop.length q
    omega
  have hss_cop : StrictSorted lcop := filter_strictSorted_345 _ l hl.1
  have hmem_cop : ∀ x ∈ lcop, 1 ≤ x ∧ x % p ≠ 0 := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxl, hxp⟩
    exact ⟨hl.2 x hxl, of_decide_eq_true hxp⟩
  have hdom : S ≤ powSum k lcop :=
    powSum_ge_coprimeListFrom p k (p * (q - 1) + 1) (q - 1) 1 lcop hss_cop hmem_cop hlen_ge
  have hfilt_le : powSum k lcop ≤ powSum k l := powSum_filter_le k _ l
  have hqpos : 0 < q := by have := hzm.2.1; omega
  omega

theorem zero_one_mod_min_sum_bound (k p q T : Nat) (hzm : IsZeroOneMod k p q)
    (hge : q ≤ minCoprimePowSum p k (q - 1)) (hth : IsThreshold k T) :
    minCoprimePowSum p k (q - 1) - q + 1 ≤ T := by
  by_cases hle : minCoprimePowSum p k (q - 1) - q + 1 ≤ T
  · exact hle
  · exfalso
    exact zero_one_mod_not_sum k p q hzm hge (hth _ (by omega))

-- ============================================================================
-- Part 4: Anti-Mean Modular Counting Bound (Theorem 3, End-to-End Pure Lean 4)
-- ============================================================================

/-- Count of integers in `{1, ..., m}` divisible by `p`. -/
def countDiv (p : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countDiv p m + if (m + 1) % p == 0 then 1 else 0

/-- Count of integers in `{1, ..., m}` NOT divisible by `p`. -/
def countCoprime (p : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countCoprime p m + if (m + 1) % p == 0 then 0 else 1

/-- Exact number of subsets of `{1, ..., n}` of size `≡ r (mod q)`. -/
def sumBinomMod : Nat → Nat → Nat → Nat
  | 0, q, r => if r % q == 0 then 1 else 0
  | n + 1, q, r =>
    sumBinomMod n q (r % q) + sumBinomMod n q ((r % q + q - 1) % q)

private theorem filter_append_len (pred : Nat → Bool) (l₁ l₂ : List Nat) :
    ((l₁ ++ l₂).filter pred).length = (l₁.filter pred).length + (l₂.filter pred).length := by
  rw [List.filter_append, List.length_append]

private theorem filter_map_add_mod (l : List Nat) (a q r : Nat) :
    ((l.map (· + a)).filter (fun s => decide (s % q = r))).length =
      (l.filter (fun s => decide ((s + a) % q = r))).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases decide ((x + a) % q = r) <;> simp [ih]

/-- Exact residue-class subset count in `powerSubsetSums k m` under `IsZeroOneMod k p q`. -/
theorem powerSubsetSums_mod_count (k p q : Nat) (hzm : IsZeroOneMod k p q) :
    ∀ (m r : Nat), r < q →
      ((powerSubsetSums k m).filter (fun s => decide (s % q = r))).length =
        2 ^ (countDiv p m) * sumBinomMod (countCoprime p m) q r := by
  intro m
  induction m with
  | zero =>
    intro r hr
    simp only [powerSubsetSums, countDiv, countCoprime, sumBinomMod, Nat.pow_zero, Nat.one_mul,
               List.filter_cons, List.filter_nil]
    have hrmod : r % q = r := Nat.mod_eq_of_lt hr
    rw [hrmod]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have h1 : decide (0 % q = r) = false := decide_eq_false (by rw [Nat.zero_mod]; omega)
      have h2 : (r == 0) = false := beq_eq_false_iff_ne.mpr hr0
      rw [h1, h2]; rfl
  | succ m ih =>
    intro r hr
    simp only [powerSubsetSums, filter_append_len, filter_map_add_mod, countDiv, countCoprime]
    have hqpos : 0 < q := by have := hzm.2.1; omega
    by_cases hmp : (m + 1) % p = 0
    · have hbeq : ((m + 1) % p == 0) = true := beq_iff_eq.mpr hmp
      rw [hbeq]; simp only [↓reduceIte, Nat.add_zero]
      have h0 : ((m + 1) ^ k) % q = 0 := hzm.2.2.1 (m + 1) hmp
      have hsame : (powerSubsetSums k m).filter (fun s => decide ((s + (m + 1) ^ k) % q = r)) =
          (powerSubsetSums k m).filter (fun s => decide (s % q = r)) := by
        have hpred : (fun s => decide ((s + (m + 1) ^ k) % q = r)) =
            (fun s => decide (s % q = r)) := by
          funext s
          have : (s + (m + 1) ^ k) % q = s % q := by
            rw [Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod]
          rw [this]
        rw [hpred]
      rw [hsame, ih r hr, Nat.pow_succ]
      grind
    · have hbeq : ((m + 1) % p == 0) = false := beq_eq_false_iff_ne.mpr hmp
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h1 : ((m + 1) ^ k) % q = 1 := hzm.2.2.2 (m + 1) hmp
      let rprev := (r + q - 1) % q
      have hrprev_lt : rprev < q := Nat.mod_lt _ hqpos
      have hshift : (powerSubsetSums k m).filter (fun s => decide ((s + (m + 1) ^ k) % q = r)) =
          (powerSubsetSums k m).filter (fun s => decide (s % q = rprev)) := by
        have hpred : (fun s => decide ((s + (m + 1) ^ k) % q = r)) =
            (fun s => decide (s % q = rprev)) := by
          funext s
          have heq : ((s + (m + 1) ^ k) % q = r) ↔ (s % q = rprev) := by
            have hmod : (s + (m + 1) ^ k) % q = (s % q + 1) % q := by
              rw [Nat.add_mod, h1]
            rw [hmod]
            have hs_lt : s % q < q := Nat.mod_lt s hqpos
            constructor
            · intro h
              by_cases hlast : s % q + 1 < q
              · rw [Nat.mod_eq_of_lt hlast] at h
                have : rprev = s % q := by
                  show (r + q - 1) % q = s % q
                  have : r + q - 1 = s % q + q := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
                exact this.symm
              · have hsq : s % q + 1 = q := by omega
                rw [hsq, Nat.mod_self] at h
                subst h
                show s % q = (0 + q - 1) % q
                rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
                omega
            · intro h
              rw [h]
              by_cases hr0 : r = 0
              · subst hr0
                have hrp : rprev = q - 1 := by
                  show (0 + q - 1) % q = q - 1
                  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
                rw [hrp, Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mod_self]
              · have hrp : rprev = r - 1 := by
                  show (r + q - 1) % q = r - 1
                  have : r + q - 1 = (r - 1) + q := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r - 1 < q)]
                rw [hrp, Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.mod_eq_of_lt hr]
          by_cases hcond : (s + (m + 1) ^ k) % q = r
          · rw [decide_eq_true hcond, decide_eq_true (heq.mp hcond)]
          · rw [decide_eq_false hcond, decide_eq_false (fun h => hcond (heq.mpr h))]
        rw [hpred]
      rw [hshift, ih r hr, ih rprev hrprev_lt]
      simp only [sumBinomMod, Nat.mod_eq_of_lt hr, Nat.mul_add]
      rfl

/-- **Theorem 3 (Anti-Mean Modular Counting Bound, End-to-End Pure Lean 4)**:
    Under `IsZeroOneMod k p q`, for every `m ≥ 1`, every residue `r < q`, and any
    `L < (m + 1)^k` with `L % q = r`, letting `B := 2^(countDiv p m) * sumBinomMod (countCoprime p m) q r`,
    every threshold `T` satisfies `L + 1 ≤ T + B * q` (i.e., `T(n^k) ≥ L - B * q + 1`). -/
theorem anti_mean_modular_counting_bound (k p q m r L T : Nat)
    (hzm : IsZeroOneMod k p q) (hr : r < q)
    (hLlt : L < (m + 1) ^ k) (hLmod : L % q = r) (hth : IsThreshold k T) :
    L + 1 ≤ T + (2 ^ (countDiv p m) * sumBinomMod (countCoprime p m) q r) * q := by
  let B := 2 ^ (countDiv p m) * sumBinomMod (countCoprime p m) q r
  by_cases hLT : L < T
  · omega
  · have hqpos : 1 ≤ q := by have := hzm.2.1; omega
    -- Consider the arithmetic progression ending at `L` with step `q` and start `S0 = L - ((L - T) / q) * q ≥ T`
    let cnt := (L - T) / q + 1
    let S0 := L - ((L - T) / q) * q
    have hdiv_le : ((L - T) / q) * q ≤ L - T := by
      have := Nat.div_mul_le_self (L - T) q; exact this
    have hS0_ge : T ≤ S0 := by omega
    have hS0_mod : S0 % q = r := by
      have h1 : S0 + ((L - T) / q) * q = L := by omega
      have h2 : (S0 + ((L - T) / q) * q) % q = S0 % q := Nat.add_mul_mod_self_right S0 ((L - T) / q) q
      rw [← h2, h1]; exact hLmod
    let A := apList S0 q cnt
    have hAnd : A.Nodup := apList_nodup S0 q cnt hqpos
    let target := (powerSubsetSums k m).filter (fun s => decide (s % q = r))
    have hsub : ∀ x ∈ A, x ∈ target := by
      intro x hx
      rcases mem_apList.mp hx with ⟨j, hj, rfl⟩
      have hxT : T ≤ S0 + j * q := by omega
      have hxleL : S0 + j * q ≤ L := by
        have hmul : j * q ≤ ((L - T) / q) * q := Nat.mul_le_mul_right q (by omega)
        omega
      have hxlt : S0 + j * q < (m + 1) ^ k := by omega
      have hxmod : (S0 + j * q) % q = r := by
        rw [Nat.add_mul_mod_self_right, hS0_mod]
      rcases hth (S0 + j * q) hxT with ⟨l, hl, hsum⟩
      have hle_m : ∀ y ∈ l, y ≤ m := by
        intro y hy
        by_cases hgt : y ≤ m
        · exact hgt
        · have hy_ge : m + 1 ≤ y := by omega
          have hpow : (m + 1) ^ k ≤ y ^ k := pow_le_pow_left hy_ge k
          have hmem := powSum_mem_le k l y hy
          omega
      have hmem_all := powSum_mem_powerSubsetSums k m l hl hle_m
      rw [hsum] at hmem_all
      exact List.mem_filter.mpr ⟨hmem_all, decide_eq_true hxmod⟩
    have hpig := nodup_subset_length A target hAnd hsub
    rw [apList_length, powerSubsetSums_mod_count k p q hzm m r hr] at hpig
    -- `cnt = (L - T) / q + 1 ≤ B`, and `L - T < ((L - T)/q + 1) * q ≤ B * q`!
    have hlt_mul : L - T < cnt * q := by
      have hdm := Nat.div_add_mod (L - T) q
      have hmod := Nat.mod_lt (L - T) (by omega : 0 < q)
      show L - T < ((L - T) / q + 1) * q
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((L - T) / q) q]
      omega
    have hmul_le : cnt * q ≤ B * q := Nat.mul_le_mul_right q hpig
    show L + 1 ≤ T + B * q
    omega

-- Concrete kernel-checked certificates for k = 4 (q = 16):
theorem k4_min_sum_certificate :
    minCoprimePowSum 2 4 15 = 2421007 ∧ minCoprimePowSum 2 4 15 - 16 + 1 = 2420992 :=
  ⟨by decide, by decide⟩

theorem k4_threshold_lb (T : Nat) (hth : IsThreshold 4 T) : 2420992 ≤ T := by
  have hzm : IsZeroOneMod 4 2 16 := isZeroOneMod_pow2 2 (by decide)
  have h := zero_one_mod_min_sum_bound 4 2 16 T hzm (by decide) hth
  change minCoprimePowSum 2 4 15 - 16 + 1 ≤ T at h
  have hcert := k4_min_sum_certificate.2
  omega

end Erdos345
