# Submission Draft — Erdős #969

## Problem number
`969`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-969-squarefree-error
```

## Write-up (gist)
```
Problem: Erdős #969 — determine the true order of magnitude of E(x) = Q(x) - (6/pi^2)*x, where Q(x) = sum_{n<=x} mu^2(n). (Still open.)

Prior baseline (not re-claimed): erdosproblemaday.com/report/969 corrected a prose off-by-one in Mossinghoff–Oliveira e Silva–Trudgian (2021) at m = 154,953,313,738,409, certified exact decade extrema through 10^7, and isolated the RH-conditional sawtooth-sum wall.

New partial results (label: PARTIAL, all unconditional elementary-rigorous with zero external theorems):

1. Theorem 1 (Finite-sieve inclusion-exclusion bound):
   For any nonempty finite prime set S, c_S = prod_{p in S} (1 - p^{-2}), K_S = 2^{|S|-1}, and Q_S(t) = #{n <= t : p^2 ∤ n for all p in S}, we have Q(t) <= Q_S(t) and |Q_S(t) - c_S*t| < K_S for all t >= 0. For S = {2, 3, 5}, c_S = 16/25 and K_S = 4.

2. Theorem 2 (Explicit unconditional bound on |E(x)|):
   Applying Abel summation to the S-free indicator (mu^2(d) <= 1_{S-free}(d)) in the tail sum of E(x) = -x sum_{d>N} mu(d)/d^2 - sum_{d<=N} mu(d){x/d^2} yields, for EVERY real x >= 36:
   |E(x)| < (32/25)*sqrt(x) + 3518/225 < 1.28*sqrt(x) + 16.
   (Improves the textbook elementary bound |E(x)| <= 2*sqrt(x) with zero external theorems; more generally gives 2*c_S*sqrt(x) + O_S(1).)

3. Theorem 3 (Exact jump bound):
   E(n) - E(n-1) = mu^2(n) - 6/pi^2, so |E(n) - E(n-1)| <= 6/pi^2 < 0.608 for all n >= 1.

How to check: run `python verify_969.py` (pure Python stdlib, ~1.1 s). It checks Theorem 1 for 1 <= t <= 20000, the exact Fraction constant 3518/225 < 16, the tail bound for N in {10,25,50,100}, |E(x)| < 1.28*sqrt(x) + 16 for 1 <= x <= 20000 using a rational enclosure of 6/pi^2, and Theorem 3 for n <= 5000.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1-3 and wrote PROOF.md and verify_969.py (pure Python stdlib, ~1.2 s), building on the context of report/969. A separate blind referee subagent audited every step (including the Abel summation sign on Q_S) and reran verify_969.py.
```
