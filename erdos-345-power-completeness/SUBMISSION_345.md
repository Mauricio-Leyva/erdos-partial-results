# Submission Draft — Erdős #345

## Problem number
`345`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-345-power-completeness
https://github.com/Mauricio-Leyva/erdos-partial-results/blob/main/lean/Erdos345.lean
```

## Write-up (gist)
```
Problem: Erdős #345 — let T(n^k) be the threshold of completeness of the positive k-th powers {1^k, 2^k, ...} (OEIS A001661 lists T(n^k) - 1; known exactly for k <= 8). Are there infinitely many k with T(n^k) > T(n^{k+1})? (Still open; 0 prior submissions and NO PROGRESS in the site's early run.)

New partial results & end-to-end pure Lean 4 formalization (all unconditional):

1. Theorem 1 (Universal counting lower bound):
   For every k, m >= 1, T(n^k) >= (m + 1)^k - 2^m + 1.

2. Theorem 2 (Exact prime-power {0, 1}-modulus minimum-sum obstruction):
   Whenever (p, q) satisfies x^k = 0 (mod q) for p | x and x^k = 1 (mod q) for p not| x — proved in particular for (p, q) = (2, 2^{t+2}) = (2, 4k) for every k = 2^t (t >= 2) — the integer X = sum_{j=1}^{q-1} u_j^k - q (where u_1 < u_2 < ... are the positive integers coprime to p) is NOT a sum of distinct positive k-th powers, giving T(n^k) >= sum_{j=1}^{q-1} u_j^k - q + 1.
   At k = 4 (q = 16): T(n^4) >= 2,420,992 (70.7x above Theorem 1's 34,240; exact 5,134,241).
   At k = 8 (q = 32): T(n^8) >= 749,715,611,669,504 (100.2x above Theorem 1's 7.48e12; exact 4.97e15).

3. Theorem 3 & Corollary 4 (Anti-mean modular counting bound & super-polynomial 2^t inflation):
   Under the same {0, 1}-modulus condition, for every m >= 1, every residue r < q, and any L < (m+1)^k with L = r (mod q), the subset sums of {1^k, ..., m^k} contain EXACTLY B = 2^{floor(m/p)} * sum_{j = r (mod q)} C(m - floor(m/p), j) entries congruent to r (mod q), forcing
   T(n^k) >= L - B * q + 1.
   For k = 2^t (t >= 2) and q = 4k, choosing the anti-mean residue r* = (floor(m_1/2) + 2k) mod 4k places every valid odd-subset size at distance >= 2k - 1 from the binomial mean m_1/2. By Hoeffding's inequality this suppresses representable sums by exp(-(16 - o(1))*k^2 / m) and inflates the plain counting lower bound by exp(Omega(k / (log k)^2)) — yielding exact boosts of 411x at k = 16 (8.81e34 vs 2.14e32), 12,885x at k = 32 (9.74e80 vs 7.56e76), and 3.79e6x at k = 64 (4.94e183 vs 1.31e177).

How to check: run `python verify_345.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, zero mathlib, 0 sorry, 0 native_decide). `lean/Erdos345.lean` formalizes Theorems 1, 2, and 3 completely end-to-end directly from `IsThreshold` (`counting_lower_bound`, `isZeroOneMod_pow2`, `zero_one_mod_not_sum`, `zero_one_mod_min_sum_bound`, `powerSubsetSums_mod_count`, `anti_mean_modular_counting_bound`, and `k4_threshold_lb`); only the Hoeffding asymptotic Corollary 4 is prose-only.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1–3 and Corollary 4, audited OEIS A001661 and prior literature, wrote PROOF.md, verify_345.py (pure Python stdlib, <0.1 s), and lean/Erdos345.lean (pure Lean 4, zero mathlib, 0 sorry/native_decide, end-to-end from IsThreshold). I checked the Lean build and axioms.
```
