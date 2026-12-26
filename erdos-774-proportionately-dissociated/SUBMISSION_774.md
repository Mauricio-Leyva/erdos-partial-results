# Submission Draft — Erdős #774

## Problem number
`774`

## What is this?
`A verified partial result (a case, a bound, an exact value)`

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-774-proportionately-dissociated
https://github.com/Mauricio-Leyva/erdos-partial-results/blob/main/lean/Erdos774.lean
```

## Write-up (gist)
```
Problem: Erdős #774 — is every infinite proportionately dissociated set A subset N a finite union of dissociated sets? (Still open.)

Prior baseline (not re-claimed): erdosproblemaday.com/report/774 proved (modulo de Bruijn–Erdős compactness) equivalence with C(delta) = sup{chi_d(F) : rho(F) >= delta} < infinity and verified an exact table up to 15 points.

New partial results (label: PARTIAL, all unconditional elementary-rigorous):

1. Theorem 1 (Greedy upper bound on chi_d(F) and exponential min counterexample size):
   For any finite nonempty F subset N with rho(F) >= delta in (0, 1),
   chi_d(F) <= ceil(ln|F| / ln(1/(1-delta))) + 1 <= ln|F|/delta + 2.
   Equivalently, any finite set with rho(F) >= delta and chi_d(F) >= t satisfies
   |F| >= (1 - delta)^{-(t-1)} >= e^{delta*(t-1)}.

2. Theorem 2 (Exponential scale lower bound):
   Every finite dissociated set D of size d with M = max D satisfies 2^d - 1 <= d * M.
   Consequently, for any finite nonempty F with rho(F) >= delta > 0,
   alpha(F) <= log_2(1 + |F| * max F)  and  max F >= (2^{delta*|F|} - 1) / |F|.

How to check: run `python verify_774.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, no mathlib, 0 sorry, 0 native_decide). `lean/Erdos774.lean` proves the scaled arithmetic ingredients (`greedy_step_scaled`, `greedy_iter_scaled`, and `two_pow_le_scale` taking `2^d - 1 ≤ d * M` as hypothesis); it does not formalize the injective subset-sum map itself.
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) derived Theorems 1-2 and wrote PROOF.md, verify_774.py (pure Python stdlib, <0.1 s), and lean/Erdos774.lean (pure Lean 4, no mathlib, 0 sorry/native_decide), building on report/774. A blind referee subagent audited all proofs and reran verify_774.py. I checked the Lean build.
```