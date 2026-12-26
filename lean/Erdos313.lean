/-!
# Erdős #313 — Pure Lean 4 Formalization (zero external dependencies)

Formalizes the arithmetic ingredients of `erdos-313-primary-pseudoperfect/PROOF.md`:
1. `sylvester_identity`: Exact integer identity `(m - 1) * (m + 1) + m = m * (m + 1) - 1`,
   corresponding to `(1 - 1/m) + 1/(m+1) = 1 - 1/(m(m+1))`.
2. `isPrimaryPseudoArith m ps`: `listProd ps = m` and `sumQuot m ps + 1 = m`.
3. Kernel-verified proofs of the first 6 terms of OEIS A054377:
   `2, 6, 42, 1806, 47058, 2214502422`.
4. `odd_k8_lt_one`: Exact integer proof that
   `∑_{p ∈ [3,5,7,11,13,17,19,23]} (prod / p) + 1 < prod`,
   and `prod_first_9_odd = 3234846615`.
5. `odd_triple_lt_one`: `1/3 + 1/5 + 1/7 + 1/105 = 72/105 < 1`.

(Note: This file verifies the algebraic/arithmetic ingredients and the first 6 A054377
terms; it does not formalize primality of the factors or the full classification proof
of Theorem 2.)

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos313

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

/-- Exact integer check for `m = ∏ ps` and `∑_{p ∈ ps} 1/p = 1 - 1/m`. -/
def isPrimaryPseudoArith (m : Nat) (ps : List Nat) : Prop :=
  listProd ps = m ∧ sumQuot m ps + 1 = m

-- First 6 terms of OEIS A054377:
theorem a054377_1 : isPrimaryPseudoArith 2 [2] := ⟨by decide, by decide⟩
theorem a054377_2 : isPrimaryPseudoArith 6 [2, 3] := ⟨by decide, by decide⟩
theorem a054377_3 : isPrimaryPseudoArith 42 [2, 3, 7] := ⟨by decide, by decide⟩
theorem a054377_4 : isPrimaryPseudoArith 1806 [2, 3, 7, 43] := ⟨by decide, by decide⟩
theorem a054377_5 : isPrimaryPseudoArith 47058 [2, 3, 11, 23, 31] := ⟨by decide, by decide⟩
theorem a054377_6 : isPrimaryPseudoArith 2214502422 [2, 3, 11, 23, 31, 47059] := ⟨by decide, by decide⟩

/-- Exact check for `|P| = 3, p ≥ 3`: `1/3 + 1/5 + 1/7 + 1/105 = 72/105 < 1`. -/
theorem odd_triple_lt_one : sumQuot 105 [3, 5, 7] + 1 = 72 ∧ 72 < 105 := ⟨by decide, by decide⟩

/-- Exact check for Theorem 3 (`k = 8` odd primes): sum + 1/prod < 1. -/
theorem odd_k8_lt_one :
    let ps := [3, 5, 7, 11, 13, 17, 19, 23]
    listProd ps = 111546435 ∧ sumQuot 111546435 ps + 1 < 111546435 :=
  ⟨by decide, by decide⟩

/-- Product of the first 9 odd primes. -/
theorem prod_first_9_odd : listProd [3, 5, 7, 11, 13, 17, 19, 23, 29] = 3234846615 := by decide

end Erdos313
