/-!
# Erdős #875 — Pure Lean 4 Formalization (zero external dependencies)

Formalizes the exact finite arithmetic ingredients of `erdos-875-admissible-sums/PROOF.md`:
1. `prefixCard_closed`: `2 * prefixCard k n + k * (k - 1) = 2 * k * n` for `k ≤ n`.
2. `prefix_ineq_from_bound`: Given the hypothesis `prefixCard k n ≤ M`, yields
   `2 * k * n ≤ 2 * M + k * (k - 1)`. (Does not formalize `T_r` disjointness.)
3. `alpha_1618_lt_phi`, `alpha_1619_gt_phi`: Exact integer checks bracketing
   `φ = (1 + √5)/2` between `1.618` and `1.619`.

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos875

/-- Total cardinality `∑_{r=0}^{k-1} (n - r)` of the disjoint sets `T_1, ..., T_k`. -/
def prefixCard (k n : Nat) : Nat :=
  match k with
  | 0 => 0
  | j + 1 => (n - j) + prefixCard j n

/-- Closed form: `2 * prefixCard k n + k * (k - 1) = 2 * k * n` for all `k ≤ n`. -/
theorem prefixCard_closed (k n : Nat) (hk : k ≤ n) :
    2 * prefixCard k n + k * (k - 1) = 2 * k * n := by
  induction k with
  | zero => simp [prefixCard]
  | succ j ih =>
    have hj : j ≤ n := by omega
    have hih := ih hj
    simp only [prefixCard, Nat.add_sub_cancel]
    have hmul : (j + 1) * j = j * (j - 1) + 2 * j := by
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_comm (m + 1 + 1) (m + 1)]
        have : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (m + 1) 2]
        exact this
    have hstep : 2 * (n - j) + 2 * j = 2 * n := by omega
    have h2 : 2 * (j + 1) * n = 2 * j * n + 2 * n := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    rw [hmul, h2]
    omega

/-- From the disjoint-union bound `prefixCard k n ≤ M`, derive `2*k*n ≤ 2*M + k*(k-1)`. -/
theorem prefix_ineq_from_bound (k n M : Nat) (hk : k ≤ n) (hb : prefixCard k n ≤ M) :
    2 * k * n ≤ 2 * M + k * (k - 1) := by
  have h := prefixCard_closed k n hk
  omega

/-- Exact integer check: `1618^2 < 1618 * 1000 + 1000^2` (so `1.618 < φ`). -/
theorem alpha_1618_lt_phi : 1618 ^ 2 < 1618 * 1000 + 1000 ^ 2 := by decide

/-- Exact integer check: `1619^2 > 1619 * 1000 + 1000^2` (so `1.619 > φ`). -/
theorem alpha_1619_gt_phi : 1619 ^ 2 > 1619 * 1000 + 1000 ^ 2 := by decide

end Erdos875
