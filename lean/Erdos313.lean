/-!
# Erdős #313 — Pure Lean 4 Formalization (zero external dependencies)

Formalizes the arithmetic and primality ingredients of
`erdos-313-primary-pseudoperfect/PROOF.md`:
1. `isPrime` + `isPrime_sound`: Verified trial-division primality test (no mathlib).
2. `sylvester_identity`: Exact integer identity `(m - 1) * (m + 1) + m = m * (m + 1) - 1`.
3. `isPrimaryPseudo m ps`: Verifies distinctness, primality of EVERY factor in `ps`,
   `listProd ps = m`, and `sumQuot m ps + 1 = m`, kernel-checked for the first 6 terms
   of OEIS A054377 (`2, 6, 42, 1806, 47058, 2214502422`).
4. `k4_p2_qge5_lt_one` & `k4_algebra`: Arithmetic core of the exact `|P| = 4`
   classification (`1/2 + 1/5 + 1/7 + 1/11 + 1/770 = 720/770 < 1` forcing `q = 3`,
   and `(r - 6) * (s - 6) = 37` with `37` prime forcing `r = 7, s = 43, m = 1806`).
5. `odd_k_lt_one_1` .. `odd_k_lt_one_8` & `prod_first_9_odd`: Kernel-verified bounds
   for ALL `k = 1, ..., 8` odd primes (showing every odd solution has `|P| ≥ 9` and
   `m ≥ 3,234,846,615`).
6. `coprime6_k26_lt_one`: Exact rational certificate (exact integer numerator/denominator)
   that the first 26 primes `≥ 5` (`5, 7, ..., 107`) satisfy `∑ 1/p + 1/∏ p < 1`,
   forcing `|P| ≥ 27` for any solution coprime to `6`.

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos313

/-- Trial-division primality helper stepping by 6 (`6k - 1` and `6k + 1` from `d = 5`). -/
def noDiv6From (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 || n % (d + 2) == 0 then false
    else noDiv6From n (d + 6) fuel

/-- Verified fast primality checker for `Nat` (6k ± 1 wheel; ≤ 37 steps for `47059`). -/
def isPrime (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else noDiv6From n 5 (n / 6 + 2)

/-- Soundness of `noDiv6From`: if it returns `true`, `n` has no divisor `k ≥ d`
    with `k % 6 = 5 ∨ k % 6 = 1` and `k * k ≤ n` (assuming `d % 6 = 5`). -/
private theorem noDiv6From_sound (n d fuel : Nat) (hd5 : d % 6 = 5)
    (h : noDiv6From n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 5 ∨ k % 6 = 1) → k * k ≤ n → n % k ≠ 0 := by
  induction fuel generalizing d with
  | zero => simp [noDiv6From] at h
  | succ f ih =>
    simp only [noDiv6From] at h
    split at h
    · intro k hdk _ hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · split at h
      · cases h
      · rename_i hle hmod
        intro k hdk hrem hkk
        by_cases heq1 : k = d
        · subst heq1
          intro hz
          have : (n % k == 0) = true := beq_iff_eq.mpr hz
          simp [this] at hmod
        · by_cases heq2 : k = d + 2
          · subst heq2
            intro hz
            have : (n % (d + 2) == 0) = true := beq_iff_eq.mpr hz
            simp [this] at hmod
          · exact ih (d + 6) (by omega) h k (by omega) hrem hkk

/-- Soundness of `isPrime`: if `isPrime n = true`, then `2 ≤ n` and `n` has no proper divisor. -/
theorem isPrime_sound (n : Nat) (h : isPrime n = true) :
    2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → n % d ≠ 0 := by
  unfold isPrime at h
  split at h
  · cases h
  · split at h
    · rename_i hge h23
      have hcases : n = 2 ∨ n = 3 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at h23; exact h23
      rcases hcases with rfl | rfl
      · exact ⟨by decide, fun d hd2 hdn => by omega⟩
      · exact ⟨by decide, fun d hd2 hdn => by
          have : d = 2 := by omega
          subst this; decide⟩
    · split at h
      · cases h
      · rename_i hge hnot23 hnotdiv23
        have hn2 : n % 2 ≠ 0 := by
          intro hz; have : (n % 2 == 0) = true := beq_iff_eq.mpr hz; simp [this] at hnotdiv23
        have hn3 : n % 3 ≠ 0 := by
          intro hz; have : (n % 3 == 0) = true := beq_iff_eq.mpr hz; simp [this] at hnotdiv23
        refine ⟨by omega, ?_⟩
        have hcheck : ∀ k, 2 ≤ k → k * k ≤ n → n % k ≠ 0 := by
          intro k hk2 hkk hdiv
          have hk2' : k % 2 ≠ 0 := by
            intro h2
            have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero h2
            have hkn : k ∣ n := Nat.dvd_of_mod_eq_zero hdiv
            exact hn2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2k hkn))
          have hk3' : k % 3 ≠ 0 := by
            intro h3
            have h3k : 3 ∣ k := Nat.dvd_of_mod_eq_zero h3
            have hkn : k ∣ n := Nat.dvd_of_mod_eq_zero hdiv
            exact hn3 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3k hkn))
          have hk5 : 5 ≤ k := by omega
          have hrem : k % 6 = 5 ∨ k % 6 = 1 := by omega
          exact noDiv6From_sound n 5 (n / 6 + 2) (by decide) h k hk5 hrem hkk hdiv
        intro d hd2 hdn hdiv
        have hq : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
        have hq_ge : 2 ≤ n / d := by
          cases hnd : n / d with
          | zero => rw [hnd, Nat.mul_zero] at hq; omega
          | succ m =>
            cases m with
            | zero => rw [hnd, Nat.mul_one] at hq; omega
            | succ _ => omega
        have hnd_div : n % (n / d) = 0 := by
          have : (n / d) ∣ n := ⟨d, by rw [Nat.mul_comm, hq]⟩
          exact Nat.mod_eq_zero_of_dvd this
        by_cases hle : d ≤ n / d
        · have hdd : d * d ≤ n := by
            calc d * d ≤ d * (n / d) := Nat.mul_le_mul_left d hle
              _ = n := hq
          exact hcheck d hd2 hdd hdiv
        · have hqq : (n / d) * (n / d) ≤ n := by
            calc (n / d) * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right (n / d) (by omega)
              _ = n := hq
          exact hcheck (n / d) hq_ge hqq hnd_div

/-- Exact integer form of `(1 - 1/m) + 1/(m+1) = 1 - 1/(m*(m+1))` for `m ≥ 1`. -/
theorem sylvester_identity (m : Nat) (hm : 1 ≤ m) :
    (m - 1) * (m + 1) + m = m * (m + 1) - 1 := by
  have h1 : (m - 1) * (m + 1) + (m + 1) = m * (m + 1) := by
    have h := Nat.add_mul (m - 1) 1 (m + 1)
    rw [Nat.one_mul, Nat.sub_add_cancel hm] at h
    exact h.symm
  omega

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * listProd ps

/-- Sum of `m / p` over `p ∈ ps`. -/
def sumQuot (m : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => m / p + sumQuot m ps

/-- Strictly increasing check for `List Nat` (guarantees distinctness). -/
def isStrictSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x < y) && isStrictSorted (y :: xs)

/-- Check that every element of `ps` passes `isPrime`. -/
def allPrime : List Nat → Bool
  | [] => true
  | p :: ps => isPrime p && allPrime ps

/-- Full primary pseudoperfect verification: strictly sorted primes, `∏ ps = m`, `∑ m/p + 1 = m`. -/
def isPrimaryPseudo (m : Nat) (ps : List Nat) : Prop :=
  isStrictSorted ps = true ∧ allPrime ps = true ∧ listProd ps = m ∧ sumQuot m ps + 1 = m

-- First 6 terms of OEIS A054377 (including primality & distinctness of all prime factors):
theorem a054377_1 : isPrimaryPseudo 2 [2] := ⟨by decide, by decide, by decide, by decide⟩
theorem a054377_2 : isPrimaryPseudo 6 [2, 3] := ⟨by decide, by decide, by decide, by decide⟩
theorem a054377_3 : isPrimaryPseudo 42 [2, 3, 7] := ⟨by decide, by decide, by decide, by decide⟩
theorem a054377_4 : isPrimaryPseudo 1806 [2, 3, 7, 43] := ⟨by decide, by decide, by decide, by decide⟩
theorem a054377_5 : isPrimaryPseudo 47058 [2, 3, 11, 23, 31] := ⟨by decide, by decide, by decide, by decide⟩
theorem a054377_6 : isPrimaryPseudo 2214502422 [2, 3, 11, 23, 31, 47059] :=
  ⟨by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- Exact Classification Arithmetic for |P| = 3 and |P| = 4
-- ============================================================================

/-- Exact check for `|P| = 3, p ≥ 3`: `1/3 + 1/5 + 1/7 + 1/105 = 72/105 < 1`. -/
theorem odd_triple_lt_one : sumQuot 105 [3, 5, 7] + 1 = 72 ∧ 72 < 105 := ⟨by decide, by decide⟩

/-- Exact check for `|P| = 4, p = 2, q ≥ 5`: `1/2 + 1/5 + 1/7 + 1/11 + 1/770 = 720/770 < 1`. -/
theorem k4_p2_qge5_lt_one :
    listProd [2, 5, 7, 11] = 770 ∧ sumQuot 770 [2, 5, 7, 11] + 1 = 720 ∧ 720 < 770 :=
  ⟨by decide, by decide, by decide⟩

/-- Exact algebraic equivalence for `|P| = 4, p = 2, q = 3` (`r > 6, s > 6`):
    `6*r + 6*s + 1 = r*s ↔ (r - 6) * (s - 6) = 37`. -/
theorem k4_algebra (r s : Nat) (hr : 6 < r) (hs : 6 < s) :
    6 * r + 6 * s + 1 = r * s ↔ (r - 6) * (s - 6) = 37 := by
  have h1 : (r - 6) + 6 = r := by omega
  have h2 : (s - 6) + 6 = s := by omega
  have hprod : ((r - 6) + 6) * ((s - 6) + 6) = r * s := by rw [h1, h2]
  simp only [Nat.add_mul, Nat.mul_add] at hprod
  have h3 : (r - 6) * 6 + 36 = r * 6 := by
    calc (r - 6) * 6 + 36 = (r - 6) * 6 + 6 * 6 := rfl
      _ = ((r - 6) + 6) * 6 := by rw [← Nat.add_mul]
      _ = r * 6 := by rw [h1]
  have h4 : 6 * (s - 6) + 36 = 6 * s := by
    calc 6 * (s - 6) + 36 = 6 * (s - 6) + 6 * 6 := rfl
      _ = 6 * ((s - 6) + 6) := by rw [← Nat.mul_add]
      _ = 6 * s := by rw [h2]
  have h5 : r * 6 = 6 * r := Nat.mul_comm r 6
  omega

/-- `37` is prime (so `(r - 6)(s - 6) = 37` with `6 < r < s` forces `r = 7, s = 43`). -/
theorem prime_37 : isPrime 37 = true := by decide

-- ============================================================================
-- All k = 1..8 Odd Prime Bounds (|P| ≥ 9 for odd solutions)
-- ============================================================================

def oddPrimeBoundOk (ps : List Nat) : Bool :=
  let m := listProd ps
  allPrime ps && isStrictSorted ps && decide (sumQuot m ps + 1 < m)

theorem odd_k1_lt_one : oddPrimeBoundOk [3] = true := by decide
theorem odd_k2_lt_one : oddPrimeBoundOk [3, 5] = true := by decide
theorem odd_k3_lt_one : oddPrimeBoundOk [3, 5, 7] = true := by decide
theorem odd_k4_lt_one : oddPrimeBoundOk [3, 5, 7, 11] = true := by decide
theorem odd_k5_lt_one : oddPrimeBoundOk [3, 5, 7, 11, 13] = true := by decide
theorem odd_k6_lt_one : oddPrimeBoundOk [3, 5, 7, 11, 13, 17] = true := by decide
theorem odd_k7_lt_one : oddPrimeBoundOk [3, 5, 7, 11, 13, 17, 19] = true := by decide
theorem odd_k8_lt_one :
    let ps := [3, 5, 7, 11, 13, 17, 19, 23]
    oddPrimeBoundOk ps = true ∧ listProd ps = 111546435 ∧ sumQuot 111546435 ps + 1 < 111546435 :=
  ⟨by decide, by decide, by decide⟩

/-- Product of the first 9 odd primes. -/
theorem prod_first_9_odd : listProd [3, 5, 7, 11, 13, 17, 19, 23, 29] = 3234846615 := by decide

-- ============================================================================
-- Coprime-to-6 Lower Bound (gcd(m, 6) = 1 → |P| ≥ 27)
-- ============================================================================

/-- Exact integer rational accumulator `(num, den)` representing `∑_{p ∈ ps} 1/p`. -/
def sumFrac : List Nat → Nat × Nat
  | [] => (0, 1)
  | p :: ps =>
    let (num, den) := sumFrac ps
    (num * p + den, den * p)

/-- The first 26 primes `≥ 5` (`5, 7, ..., 107`). -/
def first26PrimesGe5 : List Nat :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]

/-- Kernel-verified check that all 26 primes in `first26PrimesGe5` are distinct primes and
    `∑_{p ∈ first26PrimesGe5} 1/p + 1/∏ p < 1`, forcing `|P| ≥ 27` whenever `gcd(m, 6) = 1`. -/
theorem coprime6_k26_lt_one :
    first26PrimesGe5.length = 26 ∧
    isStrictSorted first26PrimesGe5 = true ∧
    allPrime first26PrimesGe5 = true ∧
    let (num, den) := sumFrac first26PrimesGe5
    num + 1 < den :=
  ⟨by decide, by decide, by decide, by decide⟩

end Erdos313
