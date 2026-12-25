/-!
# Erdős #812 — Pure Lean 4 Formalization (zero external dependencies)

Formalizes:
1. `double_transfer`: For any symmetric function `r : Nat → Nat → Nat` satisfying
   the blue-join inequality `r m t ≥ r m (t - h) + r m (h + 1) - 1`
   (for `m ≥ 2`, `1 ≤ h ≤ t - 2`) and positivity `r m t ≥ 1`, we have
   `r (n + h) (n + h) + 2 ≥ r n n + r (h + 1) n + r (h + 1) (n + h)`
   for all `n ≥ 2` and `h ≥ 1`.
   (Equivalently, `R(n + h) - R(n) ≥ r(h + 1, n) + r(h + 1, n + h) - 2`.)
2. Exact integer proofs of the tightened waiting-interval constants:
   - `wait_L5`: `109^8 < 2 * 100^8`   (every `[x, 5x)` has `q_j > 1.09`)
   - `wait_L6`: `1148^5 < 2 * 1000^5` (every `[x, 6x)` has `q_j > 1.148`)
   - `wait_L7`: `1189^4 < 2 * 1000^4` (every `[x, 7x)` has `q_j > 1.189`)
   - `wait_L8`: `1219^7 < 4 * 1000^7` (every `[x, 8x)` has `q_j > 1.219`)

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos812

/-- Exact double-transfer lemma (Theorem 1 of `erdos-812-ramsey-gaps/PROOF.md`). -/
theorem double_transfer
    (r : Nat → Nat → Nat)
    (hsym : ∀ m t, r m t = r t m)
    (hpos : ∀ m t, 1 ≤ r m t)
    (hjoin : ∀ m t h, 2 ≤ m → 1 ≤ h → h + 2 ≤ t →
      r m (t - h) + r m (h + 1) - 1 ≤ r m t)
    (n h : Nat) (hn : 2 ≤ n) (hh : 1 ≤ h) :
    r n n + r (h + 1) n + r (h + 1) (n + h) - 2 ≤ r (n + h) (n + h) := by
  have h1 : r n n + r n (h + 1) - 1 ≤ r n (n + h) := by
    have := hjoin n (n + h) h hn hh (by omega)
    simpa [Nat.add_sub_cancel] using this
  have h2 : r (n + h) n + r (n + h) (h + 1) - 1 ≤ r (n + h) (n + h) := by
    have := hjoin (n + h) (n + h) h (by omega) hh (by omega)
    simpa [Nat.add_sub_cancel] using this
  have hp1 := hpos n n
  have hp2 := hpos (h + 1) n
  have hp3 := hpos (h + 1) (n + h)
  rw [hsym n (h + 1)] at h1
  rw [hsym (n + h) n, hsym (n + h) (h + 1)] at h2
  omega

/-- Exact integer inequality behind `q_j > 1.09` on every `[x, 5x)` (`x ≥ 2`). -/
theorem wait_L5 : 109 ^ 8 < 2 * 100 ^ 8 := by decide

/-- Exact integer inequality behind `q_j > 1.148` on every `[x, 6x)` (`x ≥ 2`). -/
theorem wait_L6 : 1148 ^ 5 < 2 * 1000 ^ 5 := by decide

/-- Exact integer inequality behind `q_j > 1.189` on every `[x, 7x)` (`x ≥ 2`). -/
theorem wait_L7 : 1189 ^ 4 < 2 * 1000 ^ 4 := by decide

/-- Exact integer inequality behind `q_j > 1.219` on every `[x, 8x)` (`x ≥ 2`). -/
theorem wait_L8 : 1219 ^ 7 < 4 * 1000 ^ 7 := by decide

end Erdos812
