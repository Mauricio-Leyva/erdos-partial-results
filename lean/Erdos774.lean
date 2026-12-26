/-!
# Erdős #774 — Pure Lean 4 Formalization (zero external dependencies)

Formalizes the core integer arithmetic lemmas of `erdos-774-proportionately-dissociated/PROOF.md`:
1. `greedy_step_scaled`: Given `|D| * den ≥ num * |F|` (representing `|D| ≥ (num/den) * |F|`),
   the remainder satisfies `|F \ D| * den ≤ (den - num) * |F|`.
2. `greedy_iter_scaled`: By induction over `r` greedy steps,
   `f r * den^r ≤ (den - num)^r * f 0`.
3. `two_pow_le_scale`: If a finite set has `2^d - 1` distinct positive values all `≤ d * M`,
   then `2^d ≤ d * M + 1`.

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos774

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

/-- Arithmetic form of Theorem 2: `2^d - 1 ≤ d * M` implies `2^d ≤ d * M + 1`. -/
theorem two_pow_le_scale (d M : Nat) (h : 2 ^ d - 1 ≤ d * M) :
    2 ^ d ≤ d * M + 1 := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  omega

end Erdos774
