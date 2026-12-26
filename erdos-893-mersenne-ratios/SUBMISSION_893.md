# Submission Draft — Erdős #893

## Problem number
`893`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-893-mersenne-ratios
```

## Write-up (gist)
```
Problem: Erdős #893 — for f(n) = sum_{k=1}^n tau(2^k - 1), does f(2n)/f(n) -> infinity? (Still open; Kovač–Luca arXiv:2506.04883v4 proved limsup = infinity.)

Prior baseline (not re-claimed): erdosproblemaday.com/report/893 already proved f(2n)/f(n) > 2 for all n >= 1, B(k) = tau(2^k+1) >= 2^{h(k)} with h(k) = tau(r) - 1_{a=0, 3|r} (k = 2^a r, r odd), the 4-fold bound with dyadic-ray obstruction P(n), and certified exact ratios through n = 138 (Kovač–Luca table through n = 603).

New partial results (label: PARTIAL, rigorous modulo Bang–Zsigmondy; all finite checks self-contained in pure Python stdlib):

1. Theorem 1: For all 16 <= n <= 2^{20}-1 = 1,048,575,
   f(2n) >= 4 f(n) + 2n - 65.
   Hence f(2n)/f(n) > 4 for all 33 <= n <= 2^{20}-1, and f(2n)/f(n) >= 3 for all 1 <= n <= 2^{20}-1 (equality iff n in {1, 2, 4}).
   Proof: Using A(2k-1) >= 2 for k >= 2 (sum >= 2n-1) and explicit proper divisors d_a | F_a verified via repeated squarings for every 5 <= a <= 19, plus F_a == 2 mod 3 (not a square), so B(2^a) = tau(F_a) >= 4. The only indices <= 2^{20}-1 with B(k) < 4 are {1,2,3,4,8,16} with exact deficit 2+4+2+8+16+32 = 64. (Conditional remark: published compositeness of F_20, F_22, F_24 extends this to n <= 2^{33}-1.)

2. Theorem 2: Exact classification of h(k) < 3 (k = 2^a, 2^a p for odd prime p, or k = 9 with B(9) = tau(513) = 8), yielding
   f(2n) >= 8 f(n) - 6 P(n) - 4 Q(n) - 2*1_{n>=3} + 2n - 1 (all n >= 1),
   refined to 8 f(n) - 4 P(n) - 4 Q(n) + 2n - 65 for 16 <= n <= 2^{20}-1.

3. Theorem 3: For all a >= 0 and odd r >= 1, A(2^a r) >= 2^{(a+1) tau(r) - 1 - 1_{a>=1, 3|r}}.

How to check: run `python verify_893.py` (stdlib only, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, no mathlib, 0 sorry, 0 native_decide). `lean/Erdos893.lean` checks the arithmetic ingredients of Theorem 1 (F_a ≡ 2 (mod 3) not square, all proper divisors of F_5..F_19 plus F_21 and F_23, deficit 64, 2n-65 > 0 for n >= 33, and 2^9+1 = 3^3*19); it does not prove Theorem 1 itself.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1-3 and wrote PROOF.md and verify_893.py (pure Python stdlib, < 0.1 s), building on the Bang–Zsigmondy setup in report/893. A separate blind referee subagent audited every step and reran verify_893.py. Published Fermat factors for F_5..F_19 are verified directly by modular squaring; no external database is read at runtime.
```
