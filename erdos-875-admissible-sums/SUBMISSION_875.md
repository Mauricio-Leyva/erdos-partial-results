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

Prior baseline (not re-claimed):
- For finite admissible sets in [1, N] (Erdős #874), Straus (1966) proved |B| < (4/sqrt(3) + o(1))*sqrt(N) and Deshouillers–Freiman (1999) proved the sharp bound |B| <= 2*sqrt(N + 1/4) - 1 (attained by terminal intervals {N-k+1, ..., N}), giving A(x) <= (2 + o(1))*sqrt(x) and liminf a_n/n^2 >= 1/4 pointwise.
- Erdős–Nicolas–Sárközy (1991) constructed an infinite admissible set with A(x) >> x^{5 - 2*sqrt(6)}; report/875 proved the sharp exponent 3 + 2*sqrt(2) for the C_k carry-block framework.

Partial results & end-to-end pure Lean 4 formalization (all unconditional):

1. Theorem 1 (Exact finite chain inequality):
   For every admissible set {a_1 < ... < a_n} of positive integers and every 1 <= k <= n,
   k*(3*n*(k+1) - (k+1)*(2*k+1) + 6) / 6 <= sum_{i=n-k+1}^n a_i - a_1 + 1.
   Proof: Explicit strictly increasing chains C_r subset S_r of size r*(n-r) + 1 (1 <= r <= k) are pairwise disjoint inside [a_1, sum_{i=n-k+1}^n a_i].

2. Theorem 2 (Exact cubic sum bound & infinite-vs-finite constant separation):
   Setting k = n gives sum_{i=1}^n a_i >= (n^3 + 5*n)/6 + a_1 - 1 for all n >= 1.
   For every INFINITE admissible set, this forces
   limsup_{n->inf} a_n / n^2 >= 1/2   and equivalently   liminf_{x->inf} A(x) / sqrt(x) <= sqrt(2) ≈ 1.41421 < 2,
   strictly improving the pointwise finite Deshouillers–Freiman constant 2 (and ruling out gaps a_{n+1} - a_n <= (1 - eps)*n for all large n).

3. Theorem 3 (Zero-error recovery of Straus's quadratic bound):
   Choosing k = floor((3*n + 1)/4) yields 16*a_n >= 3*n^2 for every n >= 1 (A(x) <= (4/sqrt(3))*sqrt(x) with zero error term).

How to check: run `python verify_875.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, zero mathlib, 0 sorry, 0 native_decide). `lean/Erdos875.lean` formalizes Theorems 1, 2 (finite cubic sum bound), and 3 completely end-to-end directly from `Admissible` (`admissible_chain_sum_bound`, `admissible_total_sum_bound`, `admissible_quadratic_bound`); only the analytic limsup/liminf deduction in Theorem 2 is prose-only.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1–3, audited prior literature (Straus 1966, Deshouillers–Freiman 1999), wrote PROOF.md, verify_875.py (pure Python stdlib, <0.1 s), and lean/Erdos875.lean (pure Lean 4, zero mathlib, 0 sorry/native_decide, end-to-end from Admissible). I checked the Lean build and axioms.
```
