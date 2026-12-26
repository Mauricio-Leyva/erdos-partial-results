# Submission Draft — Erdős #774

## Problem number
`774`

## What is this?
`A verified partial result (a case, a bound, an exact value)` *(Note: see prior-literature caveat below — mathematically these bounds recover classical greedy and Erdős–Moser variance orders; the main novel value here is the zero-hypothesis pure Lean 4 formalization directly from `IsDissociated`.)*

## Links
```
https://github.com/Mauricio-Leyva/erdos-partial-results/tree/main/erdos-774-proportionately-dissociated
https://github.com/Mauricio-Leyva/erdos-partial-results/blob/main/lean/Erdos774.lean
```

## Write-up (gist)
```
Problem: Erdős #774 (Alon–Erdős 1985) — is every infinite proportionately dissociated set A subset N a finite union of dissociated sets?

Prior baseline (explicitly NOT re-claimed):
- report/774 proved equivalence with C(delta) = sup{chi_d(F) : rho(F) >= delta} < infinity and verified an exact table up to 15 points.
- Greedy logarithmic coloring is standard for hereditary families; the 2^d / sqrt(d) scale bound for dissociated sets is classical (Erdős–Moser 1956; improved to (sqrt(2/pi) - o(1))*2^d/sqrt(d) by Dubroff–Fox–Xu 2021).
- Note: an unrefereed Dec 2026 Zenodo preprint (Yi Yu) claims a full affirmative resolution of #774.

Sharpened quantitative bounds & zero-hypothesis pure Lean 4 formalization:

1. Theorem 1 (Sharpened greedy upper bound):
   For any finite nonempty F subset N with rho(F) >= delta in (0, 1),
   chi_d(F) <= floor(ln|F| / ln(1/(1-delta))) + 1 <= ln|F|/delta + 1,
   and chi_d(F) >= t implies |F| >= (1 - delta)^{-(t-1)} >= e^{delta*(t-1)}.

2. Theorem 2 (Exact discrete variance scale bound):
   Every finite dissociated set D of size d >= 1 with M = max D satisfies
   2^d - 1 <= sum(D) <= d * M   and   4^d - 1 <= 3 * sum_{a in D} a^2 <= 3 * d * M^2
   (with exact equality 3 * sum(a^2) = 4^d - 1 for powers of 2).
   Hence for any finite nonempty F with rho(F) >= delta > 0 and d_0 = ceil(delta*|F|),
   max F >= sqrt((4^{d_0} - 1) / (3 * d_0)).

How to check: run `python verify_774.py` (pure Python stdlib, < 0.1 s) and `cd ../lean && lake build` (pure Lean 4 v4.37.1, zero mathlib, 0 sorry, 0 native_decide). `lean/Erdos774.lean` proves the scaled greedy recurrence (`greedy_step_scaled`, `greedy_iter_scaled`, `greedy_zero_of_lt`) AND gives complete zero-hypothesis proofs directly from `IsDissociated` of both pigeonhole (`dissociated_sum_bound`, `dissociated_max_bound`) and the exact Erdős–Moser variance inequality (`dissociated_sumSq_bound`, `dissociated_max_sq_bound`).
```

## AI attribution (<= 400 chars)
```
Gemini (via Antigravity) sharpened Theorems 1–2, audited prior literature (Erdős–Moser 1956, Dubroff–Fox–Xu 2021), wrote PROOF.md, verify_774.py (pure Python stdlib, <0.1 s), and lean/Erdos774.lean (pure Lean 4, zero mathlib, 0 sorry/native_decide, proving 4^d - 1 <= 3*sum(a^2) directly from IsDissociated). I checked the Lean build.
```
