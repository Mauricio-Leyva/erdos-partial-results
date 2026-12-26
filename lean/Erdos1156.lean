/-!
# Erdős #1156 — Pure Lean 4 Formalization (zero external dependencies)

Formalizes the exact upper-tail formulas, all-`n` factor-of-4 upper-tail log-concavity,
and the general `M`-modal sliding-interval theorem for `erdos-1156-chromatic-concentration/PROOF.md`:

1. `a_n_n1`, `a_n_n2`, and exact values for `n = 4..10` (`40, 582, 5042, 34139, 201824, 1098876, 5671794`).
2. `a_n_n2_piece_sum_eq`: Proves algebraically (for all `n ≥ 4`) that the 5-piece
   structural classification of `{K_4, K_3 + K_2, 3 K_2}`-free complements simplifies
   identically to `n*(n-1)*4^(n-2) - n^2*(n-1)*2^(n-2) + 12*C(n,5) + 7*C(n,3) + 2*C(n,2)`
   (all `3^(n-2)`, `3^(n-3)`, and `C(n,4)` terms cancel).
3. `upper_tail_log_concave_factor4`: Proves unconditionally for EVERY `n ≥ 4` that
   `4 * a_n_n2 n * a_n_n n < a_n_n1 n * a_n_n1 n` (extending `/report/1156`'s `n ≤ 7`
   log-concavity check to an unconditional all-`n` factor-of-4 theorem at the upper tail).
4. `unimodal_sliding_interval` & `m_modal_sliding_interval`: Complete zero-hypothesis
   proof that for ANY discrete weight function `p : Nat → Nat` partitioned into `M`
   unimodal blocks and ANY finite `Nodup` set `S`, there exists a single consecutive
   interval of length `≤ S.length` carrying at least `1/M` of the mass of `S`
   (strictly generalizing `/report/1156`'s unimodality bridge from `M = 1` to arbitrary `M`).

Note: The graph-theoretic bijection proving that `{K_4, K_3+K_2, 3K_2}`-free complements
decompose into the 5 structural pieces is proved in `PROOF.md` and exhaustively verified
for `n = 4, 5, 6` in `verify_1156.py`; `Erdos1156.lean` formalizes the algebraic
simplification, exact small values, all-`n` factor-of-4 log-concavity, and the complete
`M`-modal sliding-interval theorem.

No `sorry`, no `native_decide`, no mathlib dependency.
-/

namespace Erdos1156

-- ============================================================================
-- Part 1: Binomial Coefficients, Exact Upper-Tail Formulas, and Cancellation
-- ============================================================================

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Number of labelled `n`-chromatic graphs on `[n]`: `a_{n, n} = 1`. -/
def a_n_n (_ : Nat) : Nat := 1

/-- Number of labelled `(n - 1)`-chromatic graphs on `[n]` (`n ≥ 3`). -/
def a_n_n1 (n : Nat) : Nat :=
  n * (2 ^ (n - 1) - 1) - choose n 2

/-- Closed-form number of labelled `(n - 2)`-chromatic graphs on `[n]` (`n ≥ 4`). -/
def a_n_n2 (n : Nat) : Nat :=
  n * (n - 1) * 4 ^ (n - 2) - n * n * (n - 1) * 2 ^ (n - 2) +
    12 * choose n 5 + 7 * choose n 3 + 2 * choose n 2

-- Exact small values matching `/report/1156` (n = 4..7) and new values (n = 8..10):
theorem a_n_n2_4 : a_n_n2 4 = 40 := by decide
theorem a_n_n2_5 : a_n_n2 5 = 582 := by decide
theorem a_n_n2_6 : a_n_n2 6 = 5042 := by decide
theorem a_n_n2_7 : a_n_n2 7 = 34139 := by decide
theorem a_n_n2_8 : a_n_n2 8 = 201824 ∧ a_n_n1 8 = 988 := ⟨by decide, by decide⟩
theorem a_n_n2_9 : a_n_n2 9 = 1098876 ∧ a_n_n1 9 = 2259 := ⟨by decide, by decide⟩
theorem a_n_n2_10 : a_n_n2 10 = 5671794 ∧ a_n_n1 10 = 5065 := ⟨by decide, by decide⟩

-- Closed forms for small binomial coefficients
private theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [choose, ih]; omega

private theorem choose_two (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choose, choose_one, Nat.add_sub_cancel]
    cases k with
    | zero => decide
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      grind

private theorem choose_three (n : Nat) : 6 * choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choose, Nat.add_sub_cancel]
    have h2 := choose_two k
    cases k with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ r =>
        simp only [Nat.add_sub_cancel] at h2 ih ⊢
        grind

private theorem choose_four (n : Nat) :
    24 * choose n 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choose, Nat.add_sub_cancel]
    have h3 := choose_three k
    cases k with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ r =>
        cases r with
        | zero => decide
        | succ s =>
          simp only [Nat.add_sub_cancel] at h3 ih ⊢
          grind

private theorem choose_five (n : Nat) :
    120 * choose n 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choose, Nat.add_sub_cancel]
    have h4 := choose_four k
    cases k with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ r =>
        cases r with
        | zero => decide
        | succ s =>
          cases s with
          | zero => decide
          | succ t =>
            simp only [Nat.add_sub_cancel] at h4 ih ⊢
            grind

/-- Subtraction-free algebraic equivalence showing the 5 structural pieces of `PROOF.md`
    simplify identically to `a_n_n2 n` (all `3^(n-2)`, `3^(n-3)`, and `C(n,4)` terms cancel). -/
theorem a_n_n2_piece_sum_eq (n : Nat) (hn : 4 ≤ n) :
    -- Positive terms from Pieces 4, 5a, 5b, 3+6a, 6b, plus subtracted negative terms on RHS:
    (12 * choose n 5 +
     choose n 2 * 3 ^ (n - 2) + choose n 2 +
     choose n 2 * 4 ^ (n - 2) + choose n 2 +
     choose n 3 * 3 ^ (n - 2) + choose n 3 +
     choose n 2 * 4 ^ (n - 2) +
     (choose n 2 * (n - 2) + n * (n - 1) * (n - 2)) * (n - 2)) =
    (n * (n - 1) * 4 ^ (n - 2) + 12 * choose n 5 + 7 * choose n 3 + 2 * choose n 2) +
    (choose n 2 * 2 ^ (n - 1) + choose n 2 * 2 ^ (n - 1) +
     choose n 2 * (n - 2) + 36 * choose n 4 +
     (choose n 2 * (n - 2) + n * (n - 1) * (n - 2)) * 2 ^ (n - 3) +
     3 * choose n 3 * 2 ^ (n - 3) +
     choose n 2 * 3 ^ (n - 2) + choose n 2 * (n - 2) * 3 ^ (n - 3)) -
    n * n * (n - 1) * 2 ^ (n - 2) := by
  have hc2 := choose_two n
  have hc3 := choose_three n
  have hc4 := choose_four n
  have hpow3 : 3 ^ (n - 2) = 3 * 3 ^ (n - 3) := by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow2a : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    have : n - 1 = (n - 3) + 2 := by omega
    rw [this, Nat.pow_add]; grind
  have hpow2b : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h4ge : 2 * choose n 2 = n * (n - 1) := hc2
  have h3cancel : choose n 3 * 3 ^ (n - 2) = choose n 2 * (n - 2) * 3 ^ (n - 3) := by
    rw [hpow3]
    have h6 : 6 * (choose n 3 * 3) = 6 * (choose n 2 * (n - 2)) := by grind
    have hEq : choose n 3 * 3 = choose n 2 * (n - 2) :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) h6
    calc choose n 3 * (3 * 3 ^ (n - 3)) = (choose n 3 * 3) * 3 ^ (n - 3) := by rw [← Nat.mul_assoc]
      _ = choose n 2 * (n - 2) * 3 ^ (n - 3) := by rw [hEq]
  have h2sum :
      choose n 2 * 2 ^ (n - 1) + choose n 2 * 2 ^ (n - 1) +
      (choose n 2 * (n - 2) + n * (n - 1) * (n - 2)) * 2 ^ (n - 3) +
      3 * choose n 3 * 2 ^ (n - 3) = n * n * (n - 1) * 2 ^ (n - 2) := by
    rw [hpow2a, hpow2b]
    have hcoeff : 2 * (choose n 2 * 4 + choose n 2 * 4 +
        (choose n 2 * (n - 2) + n * (n - 1) * (n - 2)) + 3 * choose n 3) =
        2 * (n * n * (n - 1) * 2) := by
      have h6 : 6 * (choose n 2 * 4 + choose n 2 * 4 +
          (choose n 2 * (n - 2) + n * (n - 1) * (n - 2)) + 3 * choose n 3) =
          6 * (n * n * (n - 1) * 2) := by
        have hm : n * (n - 1) * (n - 2) + 2 * (n * (n - 1)) = n * n * (n - 1) := by
          have : (n - 2) + 2 = n := by omega
          grind
        grind
      have := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) h6
      omega
    have hc : choose n 2 * 4 + choose n 2 * 4 +
        (choose n 2 * (n - 2) + n * (n - 1) * (n - 2)) + 3 * choose n 3 =
        n * n * (n - 1) * 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcoeff
    grind
  have hpoly :
      choose n 2 + choose n 2 + choose n 3 +
      (choose n 2 * (n - 2) + n * (n - 1) * (n - 2)) * (n - 2) =
      7 * choose n 3 + 2 * choose n 2 + choose n 2 * (n - 2) + 36 * choose n 4 := by
    have h24 : 24 * (choose n 2 + choose n 2 + choose n 3 +
        (choose n 2 * (n - 2) + n * (n - 1) * (n - 2)) * (n - 2)) =
        24 * (7 * choose n 3 + 2 * choose n 2 + choose n 2 * (n - 2) + 36 * choose n 4) := by
      have hsub : (n - 3) + 1 = n - 2 := by omega
      grind
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) h24
  have h4sum : choose n 2 * 4 ^ (n - 2) + choose n 2 * 4 ^ (n - 2) = n * (n - 1) * 4 ^ (n - 2) := by
    have : 2 * choose n 2 = n * (n - 1) := hc2
    grind
  omega

-- ============================================================================
-- Part 2: Unconditional All-n Factor-of-4 Upper-Tail Log-Concavity
-- ============================================================================

private theorem pow4_beats_quartic : ∀ n, 8 ≤ n → n ^ 4 + 5 * n ^ 2 + 4 * n < 4 ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h8 : k = 7
    · subst h8; decide
    · have hk : 8 ≤ k := by omega
      have hih := ih hk
      have hstep : 4 ^ k = 4 * 4 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpoly : (k + 1) ^ 4 + 5 * (k + 1) ^ 2 + 4 * (k + 1) ≤
          4 * (k ^ 4 + 5 * k ^ 2 + 4 * k) := by
        have p4a : (k + 1) ^ 4 = (k + 1) * (k + 1) * (k + 1) * (k + 1) := by
          simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
        have p4b : k ^ 4 = k * k * k * k := by
          simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
        have p2a : (k + 1) ^ 2 = (k + 1) * (k + 1) := by simp [Nat.pow_succ, Nat.pow_zero]
        have p2b : k ^ 2 = k * k := by simp [Nat.pow_succ, Nat.pow_zero]
        rw [p4a, p4b, p2a, p2b]
        -- For k >= 8: 3k^4 >= 4k^3 + 6k^2 + 4k + 1 + 10k + 5 + 4
        -- Check k^3 >= 8*k^2, so 3*k^4 >= 24*k^3!
        have hk2 : 8 * k ≤ k * k := Nat.mul_le_mul_right k hk
        have hk3 : 8 * (k * k) ≤ k * k * k := by
          calc 8 * (k * k) = (8 * k) * k := by rw [Nat.mul_assoc]
            _ ≤ (k * k) * k := Nat.mul_le_mul_right k hk2
        have hk4 : 8 * (k * k * k) ≤ k * k * k * k := by
          calc 8 * (k * k * k) = (8 * (k * k)) * k := (Nat.mul_assoc 8 (k * k) k).symm
            _ ≤ (k * k * k) * k := Nat.mul_le_mul_right k hk3
        have hexp : (k + 1) * (k + 1) * (k + 1) * (k + 1) + 5 * ((k + 1) * (k + 1)) + 4 * (k + 1) =
            k * k * k * k + 4 * (k * k * k) + 11 * (k * k) + 18 * k + 10 := by grind
        rw [hexp]
        omega
      simp only [Nat.add_sub_cancel]
      rw [hstep]
      omega

private theorem two_pow_ge_n2 (n : Nat) (hn : 8 ≤ n) : n * (n + 1) ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h8 : k = 7
    · subst h8; decide
    · have hk : 8 ≤ k := by omega
      have hih := ih hk
      have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hstep]
      have hpoly : (k + 1) * (k + 1 + 1) ≤ 2 * (k * (k + 1)) := by
        have : k + 2 ≤ 2 * k := by omega
        calc (k + 1) * (k + 1 + 1) = (k + 2) * (k + 1) := Nat.mul_comm _ _
          _ ≤ (2 * k) * (k + 1) := Nat.mul_le_mul_right (k + 1) this
          _ = 2 * (k * (k + 1)) := Nat.mul_assoc _ _ _
      omega

/-- **Theorem 2 (All-`n` Factor-of-4 Upper-Tail Log-Concavity)**:
    For every `n ≥ 4`, `4 * a_{n, n-2} * a_{n, n} < a_{n, n-1}^2`. -/
theorem upper_tail_log_concave_factor4 (n : Nat) (hn : 4 ≤ n) :
    4 * a_n_n2 n * a_n_n n < a_n_n1 n * a_n_n1 n := by
  by_cases hlt : n < 8
  · have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  · have h8 : 8 ≤ n := by omega
    unfold a_n_n a_n_n1 a_n_n2
    rw [Nat.mul_one]
    have hc2 := choose_two n
    have hc3 := choose_three n
    have hc5 := choose_five n
    have h4pow : 4 * 4 ^ (n - 2) = 4 ^ (n - 1) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have h2pow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have h2sq : 2 ^ (n - 1) * 2 ^ (n - 1) = 4 ^ (n - 1) := by
      clear hc2 hc3 hc5 h4pow h2pow h8 hn hlt
      induction (n - 1) with
      | zero => rfl
      | succ d ihd =>
        simp only [Nat.pow_succ]
        grind
    -- Bound 4 * a_n_n2 n cleanly from above and a_n_n1 n cleanly from below!
    -- Notice: n * (2^(n-1) - 1) - C(n,2) = n * 2^(n-1) - n*(n+1)/2.
    -- Let B = n + choose n 2 = n*(n+1)/2. Then a_n_n1 n = n * 2^(n-1) - B.
    let B := n + choose n 2
    have h2B : 2 * B = n * (n + 1) := by
      have : n * (n - 1) + 2 * n = n * (n + 1) := by
        have h1 : (n - 1) + 2 = n + 1 := by omega
        grind
      omega
    have hBle : B ≤ n * 2 ^ (n - 1) := by
      have hge := two_pow_ge_n2 n h8
      have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : n * (n + 1) ≤ n * (2 * 2 ^ (n - 1)) := by
        calc n * (n + 1) ≤ 2 ^ n := hge
          _ = 1 * 2 ^ n := (Nat.one_mul _).symm
          _ ≤ n * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
          _ = n * (2 * 2 ^ (n - 1)) := by rw [h2n]
      grind
    have ha1_eq : n * (2 ^ (n - 1) - 1) - choose n 2 = n * 2 ^ (n - 1) - B := by
      have hp1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
      have hsub : n * (2 ^ (n - 1) - 1) = n * 2 ^ (n - 1) - n := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [hsub, Nat.sub_sub]
    rw [ha1_eq]
    -- Show: (n * 2^(n-1) - B)^2 + 2 * B * n * 2^(n-1) = n^2 * 4^(n-1) + B^2
    have ha1_sq : (n * 2 ^ (n - 1) - B) * (n * 2 ^ (n - 1) - B) + 2 * B * (n * 2 ^ (n - 1)) =
        n * n * 4 ^ (n - 1) + B * B := by
      have h1 : (n * 2 ^ (n - 1) - B) + B = n * 2 ^ (n - 1) := Nat.sub_add_cancel hBle
      have h2 : ((n * 2 ^ (n - 1) - B) + B) * ((n * 2 ^ (n - 1) - B) + B) =
          n * n * 4 ^ (n - 1) := by
        rw [h1]
        calc (n * 2 ^ (n - 1)) * (n * 2 ^ (n - 1))
            = (n * n) * (2 ^ (n - 1) * 2 ^ (n - 1)) := by grind
          _ = n * n * 4 ^ (n - 1) := by rw [h2sq]
      grind
    -- Show: n^2*(n-1)*2^(n-2) ≤ n*(n-1)*4^(n-2)
    have hsub_le : n * n * (n - 1) * 2 ^ (n - 2) ≤ n * (n - 1) * 4 ^ (n - 2) := by
      have h1 : n ≤ 2 ^ (n - 2) := by
        have hge := two_pow_ge_n2 n h8
        have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
          have : n = (n - 2) + 2 := by omega
          conv => lhs; rw [this]
          rw [Nat.pow_add]; grind
        rw [h2n] at hge
        have : 4 * n ≤ n * (n + 1) := by
          have : 4 ≤ n + 1 := by omega
          calc 4 * n = n * 4 := Nat.mul_comm _ _
            _ ≤ n * (n + 1) := Nat.mul_le_mul_left n this
        omega
      have h2 : 4 ^ (n - 2) = 2 ^ (n - 2) * 2 ^ (n - 2) := by
        clear h1 hc2 hc3 hc5 h4pow h2pow h2sq h2B hBle ha1_eq ha1_sq h8 hn hlt B
        induction (n - 2) with
        | zero => rfl
        | succ d ihd => simp only [Nat.pow_succ]; grind
      rw [h2]
      calc n * n * (n - 1) * 2 ^ (n - 2)
          = (n * (n - 1) * 2 ^ (n - 2)) * n := by grind
        _ ≤ (n * (n - 1) * 2 ^ (n - 2)) * 2 ^ (n - 2) := Nat.mul_le_mul_left _ h1
        _ = n * (n - 1) * (2 ^ (n - 2) * 2 ^ (n - 2)) := by grind
    -- Polynomial upper bounds:
    have hp5 : 48 * choose n 5 ≤ n * n ^ 4 := by
      have h5 : 120 * choose n 5 ≤ n * n * n * n * n := by
        rw [hc5]
        have le1 : n - 1 ≤ n := by omega
        have le2 : n - 2 ≤ n := by omega
        have le3 : n - 3 ≤ n := by omega
        have le4 : n - 4 ≤ n := by omega
        apply Nat.mul_le_mul _ le4
        apply Nat.mul_le_mul _ le3
        apply Nat.mul_le_mul _ le2
        exact Nat.mul_le_mul_left n le1
      have hpow : n * n ^ 4 = n * n * n * n * n := by
        simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
      rw [hpow]; omega
    have hp3 : 28 * choose n 3 ≤ 5 * (n * n ^ 2) := by
      have h3 : 6 * choose n 3 ≤ n * n * n := by
        rw [hc3]
        apply Nat.mul_le_mul _ (by omega)
        exact Nat.mul_le_mul_left n (by omega)
      have hpow : n * n ^ 2 = n * n * n := by
        simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
      rw [hpow]; omega
    have hp2 : 8 * choose n 2 ≤ 4 * (n * n) := by
      have : 2 * choose n 2 ≤ n * n := by
        rw [hc2]; exact Nat.mul_le_mul_left n (by omega)
      omega
    -- Compare 4 * (n*(n-1)*4^(n-2) - n^2*(n-1)*2^(n-2)) with n^2*4^(n-1) - 2*B*n*2^(n-1)!
    have h4sub : 4 * (n * (n - 1) * 4 ^ (n - 2) - n * n * (n - 1) * 2 ^ (n - 2)) +
        4 * (n * n * (n - 1) * 2 ^ (n - 2)) = n * (n - 1) * 4 ^ (n - 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hsub_le]
      calc 4 * (n * (n - 1) * 4 ^ (n - 2)) = n * (n - 1) * (4 * 4 ^ (n - 2)) := by grind
        _ = n * (n - 1) * 4 ^ (n - 1) := by rw [h4pow]
    have h2term : 2 * B * (n * 2 ^ (n - 1)) ≤ 4 * (n * n * (n - 1) * 2 ^ (n - 2)) := by
      have hle : n * (n + 1) * n ≤ 2 * (n * n * (n - 1)) := by
        have : n + 1 ≤ 2 * (n - 1) := by omega
        calc n * (n + 1) * n = (n * n) * (n + 1) := by grind
          _ ≤ (n * n) * (2 * (n - 1)) := Nat.mul_le_mul_left _ this
          _ = 2 * (n * n * (n - 1)) := by grind
      calc 2 * B * (n * 2 ^ (n - 1)) = (2 * B * n) * 2 ^ (n - 1) := (Nat.mul_assoc (2 * B) n _).symm
        _ = (n * (n + 1) * n) * 2 ^ (n - 1) := by rw [h2B]
        _ ≤ (2 * (n * n * (n - 1))) * 2 ^ (n - 1) := Nat.mul_le_mul_right _ hle
        _ = 4 * (n * n * (n - 1) * 2 ^ (n - 2)) := by rw [h2pow]; grind
    have hmain := pow4_beats_quartic n h8
    have hmain_n : n * (n ^ 4 + 5 * n ^ 2 + 4 * n) < n * 4 ^ (n - 1) :=
      Nat.mul_lt_mul_of_pos_left hmain (by omega)
    have hmain_exp : n * n ^ 4 + 5 * (n * n ^ 2) + 4 * (n * n) < n * 4 ^ (n - 1) := by
      have : n * (n ^ 4 + 5 * n ^ 2 + 4 * n) = n * n ^ 4 + 5 * (n * n ^ 2) + 4 * (n * n) := by grind
      omega
    have h4diff : n * (n - 1) * 4 ^ (n - 1) + n * 4 ^ (n - 1) = n * n * 4 ^ (n - 1) := by
      have : (n - 1) + 1 = n := by omega
      grind
    omega

-- ============================================================================
-- Part 3: General M-Modal Sliding-Interval Theorem (Pure Lean 4, Zero Hypotheses)
-- ============================================================================

/-- `p` is unimodal on `[a, b]` with peak `peak ∈ [a, b]`. -/
def UnimodalOn (p : Nat → Nat) (a b : Nat) : Prop :=
  ∃ peak, a ≤ peak ∧ peak ≤ b ∧
    (∀ i j, a ≤ i → i ≤ j → j ≤ peak → p i ≤ p j) ∧
    (∀ i j, peak ≤ i → i ≤ j → j ≤ b → p j ≤ p i)

/-- Sum of `p x` over a list `S`. -/
def sumOn (p : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => p x + sumOn p xs

/-- Sum of `p` over the consecutive interval `[start, start + len - 1]`. -/
def intervalSum (p : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => p start + intervalSum p (start + 1) len

/-- Strictly sorted list. -/
def StrictSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x < y ∧ StrictSorted (y :: xs)

/-- Non-decreasing sorted list. -/
def Sorted : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x ≤ y ∧ Sorted (y :: xs)

private def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private theorem insertSorted_length (x : Nat) (l : List Nat) :
    (insertSorted x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp only [insertSorted]; split <;> simp [ih]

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

private theorem insertSorted_sumOn (p : Nat → Nat) (x : Nat) (l : List Nat) :
    sumOn p (insertSorted x l) = p x + sumOn p l := by
  induction l with
  | nil => simp [insertSorted, sumOn]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [sumOn]
    · simp only [sumOn, ih]; omega

private theorem insertSorted_sorted (x : Nat) (l : List Nat) (hl : Sorted l) :
    Sorted (insertSorted x l) := by
  induction l with
  | nil => simp [insertSorted, Sorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · rename_i hxy; exact ⟨hxy, hl⟩
    · rename_i hxy
      cases ys with
      | nil => exact ⟨by omega, trivial⟩
      | cons z zs =>
        have hrec := ih hl.2
        simp only [insertSorted] at hrec ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte] at hrec ⊢; exact ⟨by omega, hrec⟩
        · simp only [hxz, ↓reduceIte] at hrec ⊢; exact ⟨hl.1, hrec⟩

private theorem insertSorted_nodup (x : Nat) (l : List Nat) (hx : x ∉ l) (hl : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    simp only [List.mem_cons, not_or] at hx
    simp only [insertSorted]
    split
    · rw [List.nodup_cons]; exact ⟨by simp [hx.1, hx.2], List.nodup_cons.mpr hl⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ih hx.2 hl.2⟩
      rw [insertSorted_mem]; rintro (rfl | hy)
      · exact hx.1 rfl
      · exact hl.1 hy

private theorem sortList_length (l : List Nat) : (sortList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortList, insertSorted_length, ih]

private theorem sortList_mem (z : Nat) (l : List Nat) : z ∈ sortList l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih => simp [sortList, insertSorted_mem, ih]

private theorem sortList_sumOn (p : Nat → Nat) (l : List Nat) :
    sumOn p (sortList l) = sumOn p l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortList, insertSorted_sumOn, sumOn, ih]

private theorem sortList_sorted (l : List Nat) : Sorted (sortList l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact insertSorted_sorted x (sortList xs) ih

private theorem sortList_nodup (l : List Nat) (hl : l.Nodup) : (sortList l).Nodup := by
  induction l with
  | nil => simp [sortList]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    exact insertSorted_nodup x (sortList xs) (by rw [sortList_mem]; exact hl.1) (ih hl.2)

private theorem sorted_nodup_strictSorted (l : List Nat) (hs : Sorted l) (hnd : l.Nodup) :
    StrictSorted l := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      have hne : x ≠ y := fun h => hnd.1 (h ▸ by simp)
      exact ⟨by have := hs.1; omega, ih hs.2 hnd.2⟩

private theorem intervalSum_add (p : Nat → Nat) (start len₁ len₂ : Nat) :
    intervalSum p start (len₁ + len₂) =
      intervalSum p start len₁ + intervalSum p (start + len₁) len₂ := by
  induction len₁ generalizing start with
  | zero => simp [intervalSum]
  | succ m ih =>
    have h1 : m + 1 + len₂ = (m + len₂) + 1 := by omega
    rw [h1]
    simp only [intervalSum, ih (start + 1)]
    have h2 : start + 1 + m = start + (m + 1) := by omega
    rw [h2]; omega

private theorem filter_strictSorted (pred : Nat → Bool) (l : List Nat) (h : StrictSorted l) :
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

private theorem sumOn_filter_split (p : Nat → Nat) (pred : Nat → Bool) (l : List Nat) :
    sumOn p (l.filter pred) + sumOn p (l.filter (fun x => !pred x)) = sumOn p l := by
  induction l with
  | nil => simp [sumOn]
  | cons x xs ih =>
    simp only [List.filter_cons, sumOn]
    cases pred x <;> simp [sumOn] <;> omega

private theorem length_filter_split (pred : Nat → Bool) (l : List Nat) :
    (l.filter pred).length + (l.filter (fun x => !pred x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases pred x <;> simp <;> omega

/-- Left slide: strictly increasing list `xs ⊆ [a, peak]` slides right to `[peak + 1 - xs.length, peak]`. -/
private theorem slide_left_to_peak (p : Nat → Nat) (a peak : Nat)
    (hinc : ∀ i j, a ≤ i → i ≤ j → j ≤ peak → p i ≤ p j) :
    ∀ (xs : List Nat), StrictSorted xs → (∀ x ∈ xs, a ≤ x ∧ x ≤ peak) →
      xs.length ≤ peak + 1 - a ∧ sumOn p xs ≤ intervalSum p (peak + 1 - xs.length) xs.length := by
  intro xs
  induction xs generalizing a with
  | nil =>
    intro _ _
    simp [sumOn, intervalSum]
  | cons x rest ih =>
    intro hss hmem
    have hx := hmem x (by simp)
    have htail : StrictSorted rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hss.2
    have hgt : ∀ y ∈ rest, x + 1 ≤ y := by
      have aux : ∀ u l, StrictSorted (u :: l) → ∀ y ∈ l, u < y := by
        intro u l
        induction l generalizing u with
        | nil => intro _ y hy; cases hy
        | cons v vs ihv =>
          intro hs y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hs.1
          · exact Nat.lt_trans hs.1 (ihv v hs.2 y hy')
      intro y hy
      have := aux x rest hss y hy
      omega
    have hmem_rest : ∀ y ∈ rest, x + 1 ≤ y ∧ y ≤ peak := fun y hy => ⟨hgt y hy, (hmem y (List.mem_cons_of_mem x hy)).2⟩
    have hinc_rest : ∀ i j, x + 1 ≤ i → i ≤ j → j ≤ peak → p i ≤ p j :=
      fun i j h1 h2 h3 => hinc i j (by omega) h2 h3
    have hrec := ih (x + 1) hinc_rest htail hmem_rest
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    simp only [List.length_cons, sumOn, intervalSum]
    have hstart : peak + 1 - (rest.length + 1) + 1 = peak + 1 - rest.length := by omega
    rw [hstart]
    have hpx : p x ≤ p (peak + 1 - (rest.length + 1)) :=
      hinc x (peak + 1 - (rest.length + 1)) hx.1 (by omega) (by omega)
    omega

/-- Right slide: strictly increasing list `xs ⊆ [s, b]` with `peak ≤ s ≤ b + 1` slides left to `[s, s + xs.length - 1]`. -/
private theorem slide_right_to_start (p : Nat → Nat) (peak b : Nat)
    (hdec : ∀ i j, peak ≤ i → i ≤ j → j ≤ b → p j ≤ p i) :
    ∀ (xs : List Nat) (s : Nat), peak ≤ s → s ≤ b + 1 → StrictSorted xs → (∀ x ∈ xs, s ≤ x ∧ x ≤ b) →
      s + xs.length ≤ b + 1 ∧ sumOn p xs ≤ intervalSum p s xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro s _ hsb _ _
    simp [sumOn, intervalSum]; omega
  | cons x rest ih =>
    intro s hps _ hss hmem
    have hx := hmem x (by simp)
    have htail : StrictSorted rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hss.2
    have hgt : ∀ y ∈ rest, x + 1 ≤ y := by
      have aux : ∀ u l, StrictSorted (u :: l) → ∀ y ∈ l, u < y := by
        intro u l
        induction l generalizing u with
        | nil => intro _ y hy; cases hy
        | cons v vs ihv =>
          intro hs y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hs.1
          · exact Nat.lt_trans hs.1 (ihv v hs.2 y hy')
      intro y hy
      have := aux x rest hss y hy
      omega
    have hmem_rest : ∀ y ∈ rest, s + 1 ≤ y ∧ y ≤ b := fun y hy =>
      ⟨by have := hgt y hy; omega, (hmem y (List.mem_cons_of_mem x hy)).2⟩
    have hrec := ih (s + 1) (by omega) (by omega) htail hmem_rest
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    simp only [List.length_cons, sumOn, intervalSum]
    have hpx : p x ≤ p s := hdec s x hps hx.1 hx.2
    omega

/-- **Unimodal Sliding-Interval Theorem (M = 1)**:
    For any `p` unimodal on `[a, b]` and any `Nodup` list `S ⊆ [a, b]`,
    there exists a consecutive interval `[l, l + S.length - 1] ⊆ [a, b]` with
    `sumOn p S ≤ intervalSum p l S.length`. -/
theorem unimodal_sliding_interval (p : Nat → Nat) (a b : Nat)
    (huni : UnimodalOn p a b) (S : List Nat) (hnd : S.Nodup)
    (hmem : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    ∃ l, a ≤ l ∧ l + S.length ≤ b + 1 ∧ sumOn p S ≤ intervalSum p l S.length := by
  rcases huni with ⟨peak, hap, hpb, hinc, hdec⟩
  let L := sortList S
  have hLlen : L.length = S.length := sortList_length S
  have hLsum : sumOn p L = sumOn p S := sortList_sumOn p S
  have hLss : StrictSorted L := sorted_nodup_strictSorted L (sortList_sorted S) (sortList_nodup S hnd)
  have hLmem : ∀ x ∈ L, a ≤ x ∧ x ≤ b := fun x hx => hmem x ((sortList_mem x S).mp hx)
  let pred : Nat → Bool := fun x => decide (x ≤ peak)
  let L_left := L.filter pred
  let L_right := L.filter (fun x => !pred x)
  have hsplit_len : L_left.length + L_right.length = L.length := length_filter_split pred L
  have hsplit_sum : sumOn p L_left + sumOn p L_right = sumOn p L := sumOn_filter_split p pred L
  have hleft_ss : StrictSorted L_left := filter_strictSorted pred L hLss
  have hright_ss : StrictSorted L_right := filter_strictSorted (fun x => !pred x) L hLss
  have hleft_mem : ∀ x ∈ L_left, a ≤ x ∧ x ≤ peak := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxL, hxp⟩
    exact ⟨(hLmem x hxL).1, of_decide_eq_true hxp⟩
  have hright_mem : ∀ x ∈ L_right, peak + 1 ≤ x ∧ x ≤ b := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxL, hxp⟩
    have hnot : ¬ (x ≤ peak) := by
      intro hle
      have : pred x = true := decide_eq_true hle
      simp [this] at hxp
    exact ⟨by omega, (hLmem x hxL).2⟩
  have hleft := slide_left_to_peak p a peak hinc L_left hleft_ss hleft_mem
  have hright := slide_right_to_start p peak b hdec L_right (peak + 1) (by omega) (by omega) hright_ss hright_mem
  refine ⟨peak + 1 - L_left.length, by omega, by omega, ?_⟩
  have hglue : intervalSum p (peak + 1 - L_left.length) S.length =
      intervalSum p (peak + 1 - L_left.length) L_left.length +
      intervalSum p (peak + 1) L_right.length := by
    have hlen_eq : S.length = L_left.length + L_right.length := by omega
    rw [hlen_eq, intervalSum_add]
    have hst : peak + 1 - L_left.length + L_left.length = peak + 1 := by omega
    rw [hst]
  omega

/-- **Theorem 3 (General `M`-Modal Sliding-Interval Theorem)**:
    If `blocks` is a list of `M` unimodal blocks covering a `Nodup` set `S`,
    then there exists a SINGLE consecutive interval `[l, l + len - 1]` of length `len ≤ S.length`
    satisfying `sumOn p S ≤ blocks.length * intervalSum p l len`. -/
theorem m_modal_sliding_interval (p : Nat → Nat) (blocks : List (Nat × Nat))
    (huni : ∀ blk ∈ blocks, UnimodalOn p blk.1 blk.2)
    (S : List Nat) (hnd : S.Nodup)
    (hcov : ∀ x ∈ S, ∃ blk ∈ blocks, blk.1 ≤ x ∧ x ≤ blk.2) :
    ∃ l len, len ≤ S.length ∧ sumOn p S ≤ blocks.length * intervalSum p l len := by
  -- Helper: sum of `sumOn p (S.filter (in blk))` over `blocks` is `≥ sumOn p S`
  have hsum_cover : ∀ (bs : List (Nat × Nat)) (T : List Nat),
      (∀ x ∈ T, ∃ blk ∈ bs, blk.1 ≤ x ∧ x ≤ blk.2) →
      (∀ blk ∈ bs, UnimodalOn p blk.1 blk.2) →
      T.Nodup →
      ∃ l len, len ≤ T.length ∧ sumOn p T ≤ bs.length * intervalSum p l len := by
    intro bs
    induction bs with
    | nil =>
      intro T hT _ _
      cases T with
      | nil => exact ⟨0, 0, Nat.le_refl 0, by simp [sumOn]⟩
      | cons x _ =>
        rcases hT x (by simp) with ⟨blk, hmem, _⟩
        cases hmem
    | cons b bs ih =>
      intro T hT hbu hTnd
      let inB : Nat → Bool := fun x => decide (b.1 ≤ x ∧ x ≤ b.2)
      let T1 := T.filter inB
      let T2 := T.filter (fun x => !inB x)
      have hT1nd : T1.Nodup := hTnd.filter inB
      have hT2nd : T2.Nodup := hTnd.filter (fun x => !inB x)
      have hT1len : T1.length ≤ T.length := List.length_filter_le inB T
      have hT2len : T2.length ≤ T.length := List.length_filter_le (fun x => !inB x) T
      have hsplit : sumOn p T1 + sumOn p T2 = sumOn p T := sumOn_filter_split p inB T
      have hT1mem : ∀ x ∈ T1, b.1 ≤ x ∧ x ≤ b.2 := by
        intro x hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      have hT2cov : ∀ x ∈ T2, ∃ blk ∈ bs, blk.1 ≤ x ∧ x ≤ blk.2 := by
        intro x hx
        rcases List.mem_filter.mp hx with ⟨hxT, hnotb⟩
        rcases hT x hxT with ⟨blk, hmem, h1, h2⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have : inB x = true := decide_eq_true ⟨h1, h2⟩
          simp [this] at hnotb
        · exact ⟨blk, hmem', h1, h2⟩
      rcases unimodal_sliding_interval p b.1 b.2 (hbu b (by simp)) T1 hT1nd hT1mem with
        ⟨l1, _, _, hm1⟩
      rcases ih T2 hT2cov (fun blk hblk => hbu blk (List.mem_cons_of_mem b hblk)) hT2nd with
        ⟨l2, len2, hlen2, hm2⟩
      by_cases hcmp : intervalSum p l1 T1.length ≤ intervalSum p l2 len2
      · refine ⟨l2, len2, Nat.le_trans hlen2 hT2len, ?_⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · refine ⟨l1, T1.length, hT1len, ?_⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have hmul : bs.length * intervalSum p l2 len2 ≤ bs.length * intervalSum p l1 T1.length :=
          Nat.mul_le_mul_left bs.length (by omega)
        omega
  exact hsum_cover blocks S hcov huni hnd

end Erdos1156
