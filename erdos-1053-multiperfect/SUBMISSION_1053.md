# Submission Draft — Erdős #1053

## Problem number
`1053`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-1053-multiperfect
```

## Write-up (gist)
```
Problem: Erdős #1053 — for multiply-perfect numbers sigma(n) = k*n, must k = o(log log n)? (Still open.)

Prior baseline (not re-claimed): erdosproblemaday.com/report/1053 proved the Euler-product support-defect equivalence with sum_{p<=log n, p∤n} 1/p -> inf, classified squarefree cases, noted k < P^+(n), and audited known examples up to 10^8.

New partial results (label: PARTIAL):

1. Theorem 1 (explicit-Mertens consequence; rigorous modulo Rosser–Schoenfeld 1962 Thm 8 for k >= 11, verified directly for k = 9, 10):
   For every n with sigma(n) = k*n and k >= 9, setting K = e^{-gamma}*k,
   P^+(n) > exp((K + sqrt(K^2 - 2))/2) > exp(e^{-gamma}*k - 1/(e^{-gamma}*k)).
   If k >= 11 (or P^+(n) >= 286) and q <= P^+(n) is the smallest prime not dividing n, K improves to (q/(q-1))*e^{-gamma}*k.
   This improves the linear bound P^+(n) > k from report/1053 to exponential in k.

2. Theorem 2 (unconditional, exact Fraction arithmetic; see OEIS A005579 for omega_min(k)):
   Exact tables of omega_min(k) and P_min(k) for 2 <= k <= 12, plus the exact odd transfer omega_min_odd(k) = omega_min(2k) - 1, P_min_odd(k) = P_min(2k). In particular, any 12-perfect number satisfies omega(n) >= 142, P^+(n) >= 821, and n >= primorial(142) > 10^{338}.

3. Theorem 3 (unconditional elementary):
   Generalized Euler 2-adic structure for odd n with sigma(n) = k*n:
   - k odd => n = m^2;
   - k == 2 (mod 4) => n = q^e m^2 with q == e == 1 (mod 4);
   - k == 4 (mod 8) => exact 3-case classification via v_2(sigma(p^a)).

How to check: run `python verify_1053.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, no mathlib, 0 sorry, 0 native_decide). `lean/Erdos1053.lean` formally proves `geomSum_odd_factor`, `evenGeomSum_mod4`, exact parity/mod-4 lemmas, and `odd_transfer_gt`.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1-3 and wrote PROOF.md and verify_1053.py (pure Python stdlib, < 0.1 s), building on report/1053 and Rosser–Schoenfeld (1962) Thm 8. A separate blind referee subagent audited all three proofs (including the quadratic root sign and 2-adic classification) and reran verify_1053.py.
```
