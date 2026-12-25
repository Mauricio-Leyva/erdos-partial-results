/-!
# Erdős #1053 — Pure Lean 4 Formalization (zero external dependencies)

Formalizes the core unconditional arithmetic lemmas of `erdos-1053-multiperfect/PROOF.md`:
1. `geomSum p a = 1 + p + p^2 + ... + p^a = σ(p^a)` for prime `p`.
2. `geomSum_odd_of_even_exp`: If `p` is odd and `a` is even, `geomSum p a` is odd.
3. `geomSum_odd_factor`: For all `p, t`, `geomSum p (2 * t + 1) = (p + 1) * evenGeomSum p t`.
4. `evenGeomSum_mod4`: For every odd `p` and every `t : Nat`,
   `evenGeomSum p t % 4 = (t + 1) % 4`.
   This directly underpins Theorem 3's exact `v_2(σ(p^a))` classification for
   `k` odd, `k ≡ 2 (mod 4)`, and `k ≡ 4 (mod 8)`.
5. `odd_transfer_arithmetic`: If `2 * P > 2 * k`, then removing `p = 2` yields `P > k`
   (underpinning `ω_min_odd(k) = ω_min(2k) - 1`).

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos1053

/-- `geomSum p a = 1 + p + p^2 + ... + p^a`. -/
def geomSum (p : Nat) : Nat → Nat
  | 0 => 1
  | a + 1 => geomSum p a + p ^ (a + 1)

/-- `evenGeomSum p t = 1 + p^2 + p^4 + ... + p^(2t)`. -/
def evenGeomSum (p : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => evenGeomSum p t + p ^ (2 * (t + 1))

/-- For any odd `p`, `p^n % 2 = 1`. -/
theorem odd_pow_mod2 (p n : Nat) (hp : p % 2 = 1) : (p ^ n) % 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

/-- For any odd `p`, `p^(2n) % 4 = 1`. -/
theorem odd_sq_pow_mod4 (p n : Nat) (hp : p % 2 = 1) : (p ^ (2 * n)) % 4 = 1 := by
  have hsq : (p * p) % 4 = 1 := by
    have hlt : p % 4 < 4 := Nat.mod_lt p (by decide)
    have hmod : (p * p) % 4 = ((p % 4) * (p % 4)) % 4 := Nat.mul_mod p p 4
    rw [hmod]
    have hodd : p % 4 = 1 ∨ p % 4 = 3 := by omega
    cases hodd with
    | inl h => rw [h]
    | inr h => rw [h]
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hexp, Nat.pow_add, Nat.mul_mod, ih, Nat.pow_two, hsq]

/-- For any odd `p`, `geomSum p a % 2 = (a + 1) % 2`. -/
theorem geomSum_mod2 (p a : Nat) (hp : p % 2 = 1) : geomSum p a % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp [geomSum]
  | succ a ih =>
    simp only [geomSum]
    rw [Nat.add_mod, ih, odd_pow_mod2 p (a + 1) hp]
    omega

/-- If `p` is odd and `a` is even, `geomSum p a` is odd (`v_2(σ(p^a)) = 0`). -/
theorem geomSum_odd_of_even_exp (p t : Nat) (hp : p % 2 = 1) :
    geomSum p (2 * t) % 2 = 1 := by
  rw [geomSum_mod2 p (2 * t) hp]
  omega

/-- Exact factorization `geomSum p (2t + 1) = (p + 1) * evenGeomSum p t`. -/
theorem geomSum_odd_factor (p t : Nat) :
    geomSum p (2 * t + 1) = (p + 1) * evenGeomSum p t := by
  induction t with
  | zero =>
    simp [geomSum, evenGeomSum, Nat.pow_one, Nat.add_comm]
  | succ t ih =>
    have h1 : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [h1]
    show (geomSum p (2 * t + 1) + p ^ (2 * t + 2)) + p ^ (2 * t + 3) =
      (p + 1) * (evenGeomSum p t + p ^ (2 * (t + 1)))
    rw [ih, Nat.mul_add, Nat.add_assoc]
    have hpow : p ^ (2 * t + 2) + p ^ (2 * t + 3) = (p + 1) * p ^ (2 * (t + 1)) := by
      have ha : 2 * t + 2 = 2 * (t + 1) := by omega
      have hb : 2 * t + 3 = 2 * (t + 1) + 1 := by omega
      rw [ha, hb, Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm (p ^ (2 * (t + 1))) p, Nat.add_comm]
    rw [hpow]

/-- For every odd `p` and `t : Nat`, `evenGeomSum p t % 4 = (t + 1) % 4`. -/
theorem evenGeomSum_mod4 (p t : Nat) (hp : p % 2 = 1) :
    evenGeomSum p t % 4 = (t + 1) % 4 := by
  induction t with
  | zero => simp [evenGeomSum]
  | succ t ih =>
    simp only [evenGeomSum]
    rw [Nat.add_mod, ih, odd_sq_pow_mod4 p (t + 1) hp]
    omega

/-- When `a = 4m + 1` (`t = 2m`), `evenGeomSum p (2m)` is odd. -/
theorem evenGeomSum_odd_of_1_mod4 (p m : Nat) (hp : p % 2 = 1) :
    evenGeomSum p (2 * m) % 2 = 1 := by
  have h := evenGeomSum_mod4 p (2 * m) hp
  omega

/-- When `a = 8m + 3` (`t = 4m + 1`), `evenGeomSum p (4m + 1) % 4 = 2`. -/
theorem evenGeomSum_2_of_3_mod8 (p m : Nat) (hp : p % 2 = 1) :
    evenGeomSum p (4 * m + 1) % 4 = 2 := by
  have h := evenGeomSum_mod4 p (4 * m + 1) hp
  omega

/-- When `a = 8m + 7` (`t = 4m + 3`), `evenGeomSum p (4m + 3) % 4 = 0`. -/
theorem evenGeomSum_0_of_7_mod8 (p m : Nat) (hp : p % 2 = 1) :
    evenGeomSum p (4 * m + 3) % 4 = 0 := by
  have h := evenGeomSum_mod4 p (4 * m + 3) hp
  omega

/-- Exact arithmetic behind the odd-transfer `ω_min_odd(k) = ω_min(2k) - 1`. -/
theorem odd_transfer_gt (num den k : Nat) :
    (2 * num > 2 * k * den) ↔ (num > k * den) := by
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_left (by decide : 0 < 2)

end Erdos1053
