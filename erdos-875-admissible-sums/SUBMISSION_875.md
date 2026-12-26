# Submission Draft — Erdős #875

## Problem number
`875`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-875-admissible-sums
https://github.com/Mauricio-Leyva/erdos-partial-results/blob/main/lean/Erdos875.lean
```

## Write-up (gist)
```
Problem: Erdős #875 — let A = {a_1 < a_2 < ...} be an infinite admissible set (the r-fold distinct subset-sum sets S_r are pairwise disjoint for r >= 1). How slowly can A grow? (Still open.)

Prior baseline (not re-claimed): erdosproblemaday.com/report/875 proved the sharp exponent 3 + 2*sqrt(2) for the C_k carry-block construction framework and cited Erdős–Nicolas–Sárközy (1991), which constructs an admissible set with A(x) >> x^{5 - 2*sqrt(6)}.

New partial results (label: PARTIAL, all unconditional elementary-rigorous):

1. Theorem 1 (Exact finite prefix inequality):
   For any admissible set A = {a_1 < a_2 < ...} of positive integers and all 1 <= k <= n <= |A|,
   k*n - k*(k-1)/2 <= a_n + sum_{j=1}^{k-1} a_j.
   Proof: The sets T_r = {a_1 + ... + a_{r-1} + a_j : r <= j <= n} (1 <= r <= k) satisfy T_r subset S_r (hence are pairwise disjoint), |T_r| = n - r + 1, and all lie in [1, a_n + sum_{j=1}^{k-1} a_j].

2. Corollary 2: For every infinite admissible set A, a_n / n -> infinity and A(x) = o(x).

3. Theorem 3 (Golden-ratio growth barrier):
   Setting phi = (1 + sqrt(5))/2 ≈ 1.618034, every infinite admissible set satisfies
   limsup_{n->inf} (log a_n)/(log n) >= phi,
   and equivalently
   liminf_{x->inf} (log A(x))/(log x) <= 1/phi = (sqrt(5) - 1)/2 ≈ 0.618034.
   Proof: If a_m <= C*m^alpha for all m >= 1 with 1 < alpha < phi, setting k = floor((n/C)^{1/alpha}) in Theorem 1 yields n^{1 + 1/alpha - alpha} <= 8*C^{1 + 1/alpha}, contradicting alpha^2 - alpha - 1 < 0.

How to check: run `python verify_875.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, no mathlib, 0 sorry, 0 native_decide). `lean/Erdos875.lean` checks the arithmetic ingredients of Theorems 1 and 3 (`prefixCard_closed`, `prefix_ineq_from_bound` taking `prefixCard k n ≤ M` as a hypothesis, `alpha_1618_lt_phi`, and `alpha_1619_gt_phi`); it does not formalize `T_r` disjointness or the analytic limit.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1 and 3, Corollary 2, and wrote PROOF.md, verify_875.py (pure Python stdlib, <0.1 s), and lean/Erdos875.lean (pure Lean 4, no mathlib, 0 sorry/native_decide). A blind referee subagent audited all proofs and reran verify_875.py. I checked the Lean build.
```