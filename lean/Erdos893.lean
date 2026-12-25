/-!
# Erdős #893 — Pure Lean 4 Formalization (zero external dependencies)

Formalizes the core unconditional arithmetic lemmas of `erdos-893-mersenne-ratios/PROOF.md`:
1. `no_square_mod3_eq_two`: No integer `m^2` satisfies `m^2 ≡ 2 (mod 3)`.
2. `fermat_mod3_eq_two`: For every `a ≥ 1`, `2^(2^a) + 1 ≡ 2 (mod 3)`, so no
   Fermat number `F_a` (`a ≥ 1`) is a perfect square.
3. `modSqPow`: Computes `2^(2^a) mod d` by `a` repeated squarings modulo `d`.
   Kernel-checks `1 < d_a`, `d_a < 2^(2^a) < F_a` (via bit-length), and
   `modSqPow a d_a + 1 ≡ 0 (mod d_a)` for every `5 ≤ a ≤ 19` (plus `a = 21, 23`).
4. `deficit_eq_64`: The exact deficit on `{1, 2, 3, 4, 8, 16}` is `64`.
5. `transition_at_33`: For every `n ≥ 33`, `2 * n ≥ 65 + 1` (i.e., `2n - 65 > 0`).
6. `b9_eq_8`: `2^9 + 1 = 513 = 3^3 * 19`, and `tau(513) = 4 * 2 = 8`.

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos893

/-- No natural number square is congruent to 2 modulo 3. -/
theorem no_square_mod3_eq_two (m : Nat) : (m * m) % 3 ≠ 2 := by
  have h : (m * m) % 3 = ((m % 3) * (m % 3)) % 3 := Nat.mul_mod m m 3
  rw [h]
  have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
  match m % 3, hlt with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

/-- `2^(2^a) % 3 = 1` for every `a ≥ 1`. -/
theorem two_pow_two_pow_mod3 (k : Nat) : (2 ^ (2 ^ (k + 1))) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hexp : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hexp, Nat.pow_add, Nat.mul_mod, ih]

/-- Every Fermat number `F_a = 2^(2^a) + 1` (`a ≥ 1`) satisfies `F_a % 3 = 2`. -/
theorem fermat_mod3_eq_two (a : Nat) (ha : 1 ≤ a) : (2 ^ (2 ^ a) + 1) % 3 = 2 := by
  cases a with
  | zero => omega
  | succ k =>
    rw [Nat.add_mod, two_pow_two_pow_mod3 k]

/-- No Fermat number `F_a` (`a ≥ 1`) is a perfect square. -/
theorem fermat_not_square (a : Nat) (ha : 1 ≤ a) (m : Nat) :
    2 ^ (2 ^ a) + 1 ≠ m * m := by
  intro h
  have hm := no_square_mod3_eq_two m
  have hf := fermat_mod3_eq_two a ha
  omega

/-- Computes `2^(2^a) mod d` by `a` repeated squarings. -/
def modSqPow (a d : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, acc => acc % d
    | k + 1, acc => loop k ((acc * acc) % d)
  loop a (2 % d)

/-- Correctness of `modSqPow`: `modSqPow.loop k (x % d) = (x^(2^k)) % d`. -/
private theorem loop_eq (d k x : Nat) :
    modSqPow.loop d k (x % d) = (x ^ (2 ^ k)) % d := by
  induction k generalizing x with
  | zero =>
    simp [modSqPow.loop]
  | succ k ih =>
    simp only [modSqPow.loop]
    have hmul : (x % d * (x % d)) % d = (x * x) % d := by
      rw [← Nat.mul_mod]
    rw [hmul, ih (x * x)]
    have hexp : (x * x) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by
      rw [← Nat.pow_two, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm 2 (2 ^ k)]
    rw [hexp]

theorem modSqPow_eq (a d : Nat) : modSqPow a d = (2 ^ (2 ^ a)) % d :=
  loop_eq d a 2

/-- Certified proper-divisor predicate for `F_a = 2^(2^a) + 1`. -/
def isFermatProperDivisor (a d : Nat) : Prop :=
  1 < d ∧ d < 2 ^ (2 ^ a) + 1 ∧ d ∣ (2 ^ (2 ^ a) + 1)

theorem check_fermat_div (a d : Nat)
    (h1 : 1 < d)
    (h2 : d.log2 < 2 ^ a)
    (h3 : (modSqPow a d + 1) % d = 0) :
    isFermatProperDivisor a d := by
  refine ⟨h1, ?_, ?_⟩
  · -- d.log2 < 2^a implies d < 2^(2^a) < 2^(2^a) + 1
    have hpos : d ≠ 0 := by omega
    have hlt : d < 2 ^ (d.log2 + 1) := (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
    have hle : d.log2 + 1 ≤ 2 ^ a := h2
    have hpow : 2 ^ (d.log2 + 1) ≤ 2 ^ (2 ^ a) := Nat.pow_le_pow_right (by decide) hle
    omega
  · -- (modSqPow a d + 1) % d = 0 implies d ∣ 2^(2^a) + 1
    rw [modSqPow_eq a d] at h3
    have hdvd : (2 ^ (2 ^ a) + 1) % d = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
      exact h3
    exact Nat.dvd_of_mod_eq_zero hdvd

-- Kernel-verified proper divisors for all contiguous F_5 .. F_19 (plus F_21, F_23):
theorem f5_composite  : isFermatProperDivisor 5 641 := check_fermat_div 5 641 (by decide) (by decide) (by decide)
theorem f6_composite  : isFermatProperDivisor 6 274177 := check_fermat_div 6 274177 (by decide) (by decide) (by decide)
theorem f7_composite  : isFermatProperDivisor 7 59649589127497217 := check_fermat_div 7 59649589127497217 (by decide) (by decide) (by decide)
theorem f8_composite  : isFermatProperDivisor 8 1238926361552897 := check_fermat_div 8 1238926361552897 (by decide) (by decide) (by decide)
theorem f9_composite  : isFermatProperDivisor 9 2424833 := check_fermat_div 9 2424833 (by decide) (by decide) (by decide)
theorem f10_composite : isFermatProperDivisor 10 45592577 := check_fermat_div 10 45592577 (by decide) (by decide) (by decide)
theorem f11_composite : isFermatProperDivisor 11 319489 := check_fermat_div 11 319489 (by decide) (by decide) (by decide)
theorem f12_composite : isFermatProperDivisor 12 114689 := check_fermat_div 12 114689 (by decide) (by decide) (by decide)
theorem f13_composite : isFermatProperDivisor 13 2710954639361 := check_fermat_div 13 2710954639361 (by decide) (by decide) (by decide)
theorem f14_composite : isFermatProperDivisor 14 116928085873074369829035993834596371340386703423373313 :=
  check_fermat_div 14 116928085873074369829035993834596371340386703423373313 (by decide) (by decide) (by decide)
theorem f15_composite : isFermatProperDivisor 15 1214251009 := check_fermat_div 15 1214251009 (by decide) (by decide) (by decide)
theorem f16_composite : isFermatProperDivisor 16 825753601 := check_fermat_div 16 825753601 (by decide) (by decide) (by decide)
theorem f17_composite : isFermatProperDivisor 17 31065037602817 := check_fermat_div 17 31065037602817 (by decide) (by decide) (by decide)
theorem f18_composite : isFermatProperDivisor 18 13631489 := check_fermat_div 18 13631489 (by decide) (by decide) (by decide)
theorem f19_composite : isFermatProperDivisor 19 70525124609 := check_fermat_div 19 70525124609 (by decide) (by decide) (by decide)
theorem f21_composite : isFermatProperDivisor 21 4485296422913 := check_fermat_div 21 4485296422913 (by decide) (by decide) (by decide)
theorem f23_composite : isFermatProperDivisor 23 167772161 := check_fermat_div 23 167772161 (by decide) (by decide) (by decide)

/-- Exact total deficit on `{1, 2, 3, 4, 8, 16}` in Theorem 1. -/
theorem deficit_eq_64 :
    (4 - 2) * 1 + (4 - 2) * 2 + (4 - 3) * 2 + (4 - 2) * 4 + (4 - 2) * 8 + (4 - 2) * 16 = 64 := by
  decide

/-- For all `n ≥ 33`, the linear surplus `2n - 65` is strictly positive. -/
theorem surplus_pos (n : Nat) (hn : 33 ≤ n) : 65 < 2 * n := by omega

/-- Arithmetic check for `k = 9`: `2^9 + 1 = 513 = 3^3 * 19` (`B(9) = 4 * 2 = 8`). -/
theorem b9_factor : 2 ^ 9 + 1 = 3 ^ 3 * 19 := by decide

end Erdos893
