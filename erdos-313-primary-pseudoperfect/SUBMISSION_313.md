# Submission Draft — Erdős #313

## Problem number
`313`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-313-primary-pseudoperfect
https://github.com/Mauricio-Leyva/erdos-partial-results/blob/main/lean/Erdos313.lean
```

## Write-up (gist)
```
Problem: Erdős #313 — are there infinitely many pairs (m, P) with m >= 2 and P a finite nonempty set of distinct primes such that sum_{p in P} 1/p = 1 - 1/m? (Primary pseudoperfect numbers, OEIS A054377; still open. Cf. Han Wang, arXiv:2605.21518, May 2026.)

New partial results (label: PARTIAL, all unconditional elementary-rigorous):

1. Theorem 1 (Squarefree characterization):
   Every solution (m, P) satisfies m = prod_{p in P} p (squarefree, prime factors exactly P).

2. Theorem 2 (Sylvester step & exact classification for |P| <= 3):
   - If (m, P) is a solution and m+1 is prime, then (m(m+1), P union {m+1}) is a solution.
   - The only solutions with |P| <= 3 are (2, {2}), (6, {2,3}), and (42, {2,3,7}).

3. Theorem 3 (Odd lower bound):
   Every odd primary pseudoperfect number (2 not in P) requires |P| >= 9 and m >= 3,234,846,615.
   Exact rational bound for k <= 8 odd primes: 15,918,569 / 15,935,205 ≈ 0.998956 < 1.

How to check: run `python verify_313.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, no mathlib, 0 sorry, 0 native_decide). `lean/Erdos313.lean` kernel-verifies the Sylvester algebraic identity, the exact k <= 8 odd-prime rational bound, the 3,234,846,615 lower bound, and the exact identities for the first 6 terms of A054377 (2, 6, 42, 1806, 47058, 2214502422).
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) wrote PROOF.md, verify_313.py (pure Python stdlib, <0.1 s), and lean/Erdos313.lean (pure Lean 4, no mathlib, 0 sorry/native_decide), noting OEIS A054377 and Han Wang (arXiv:2605.21518). A blind referee subagent audited every step and reran verify_313.py. I checked the Lean build.
```