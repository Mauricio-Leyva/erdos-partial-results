# Submission Draft — Erdős #812

## Problem number
`812`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-812-ramsey-gaps
```

## Write-up (gist)
```
Problem: Erdős #812 — is R(n+1)/R(n) >= 1 + c for all large n, and is Delta_n = R(n+1) - R(n) >> n^2? (Both remain open.)

Prior baseline (not re-claimed): erdosproblemaday.com/report/812 proved R(n+h) - R(n) >= r(h+1, n+h) - 1, Delta_n >= 4n - 4, the h=2 HHKP bound Delta_n + Delta_{n+1} >= (1/2 + o(1)) n^2/log n, p-syndetic bounds (h=3 Mattheus–Verstraete, h=p Bradac), limsup q_n >= sqrt(2), and "every [x,6x) has q_j >= 1.1."

New partial results (label: PARTIAL, all elementary-rigorous):

1. Theorem 1 (Double-transfer lemma — exact factor-of-2 improvement for all h >= 1):
   Applying the blue-join inequality r(m,t) >= r(m,t-h) + r(m,h+1) - 1 twice instead of dropping r(n+h,n) - R(n) gives, for all n >= 2 and h >= 1,
   R(n+h) - R(n) >= r(h+1, n) + r(h+1, n+h) - 2.
   This doubles the leading constant in report/812's equations (3)-(5) for every fixed h >= 1 (e.g., h=2 HHKP becomes (1 + o(1)) n^2 / log n).

2. Lemma 2 (Supermultiplicativity via lexicographic blow-up):
   r(a(n-1)+1, b(n-1)+1) - 1 >= (r(a+1,b+1)-1)(R(n)-1), so f(ab) >= f(a)f(b) for f(m) = R(m+1) - 1.

3. Theorem 3 (Tightened elementary waiting intervals):
   For every L >= 5 and x >= 2, [x, Lx) contains j with q_j > 2^{(L-4)/(2(L-1))}. Thus every [x, 5x) has q_j > 1.09, every [x, 6x) has q_j > 1.148 (improving 1.1 in report/812), and every [x, 7x) has q_j > 1.189.

How to check: run `python verify_812.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, no mathlib, 0 sorry, 0 native_decide). `lean/Erdos812.lean` proves `double_transfer` taking symmetry, positivity, and the blue-join inequality as hypotheses, and checks the numerical integer inequalities `wait_L5`–`wait_L8` (not formal proofs of the waiting-interval bounds themselves).
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1 and 3, Lemma 2, and wrote PROOF.md and verify_812.py (pure Python stdlib, < 0.1 s), building on report/812's blue-join setup. A separate blind referee subagent audited every proof step and reran verify_812.py.
```
