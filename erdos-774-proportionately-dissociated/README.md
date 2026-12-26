# Erdős #774 — Sharpened Greedy & Exact Variance Scale Bounds (Pure Lean 4)

Self-contained quantitative bounds and zero-hypothesis pure Lean 4 formalization for [Erdős Problem #774](https://erdosproblemaday.com/problem/774):

> Is every infinite proportionately dissociated set $A \subset \mathbb{N}$ a finite union of dissociated sets?

Note on prior literature: greedy logarithmic coloring is standard for hereditary families, the $2^d / \sqrt{d}$ scale order is classical (Erdős–Moser 1956; improved to $(\sqrt{2/\pi} - o(1)) 2^d / \sqrt{d}$ by Dubroff–Fox–Xu 2021), and an unrefereed December 2026 Zenodo preprint (Yi Yu) claims a full affirmative resolution of #774. Here we provide sharpened elementary bounds and full zero-hypothesis pure Lean 4 proofs directly from `IsDissociated`:

1. **Theorem 1 (Sharpened greedy upper bound on $\chi_d(F)$):**
   $$\chi_d(F) \le \left\lfloor \frac{\ln |F|}{\ln(1/(1-\delta))} \right\rfloor + 1 \le \frac{\ln |F|}{\delta} + 1, \qquad |F| \ge (1-\delta)^{-(t-1)} \ge e^{\delta(t-1)}.$$
2. **Theorem 2 (Exact discrete variance scale bound, Lean-formalized from `IsDissociated`):** Every finite dissociated set $D$ of size $d \ge 1$ with $M = \max D$ satisfies
   $$3 \sum_{a \in D} a^2 \ge 4^d - 1 \quad (\text{tight for powers of } 2), \qquad M \ge \sqrt{\frac{4^d - 1}{3 d}},$$
   and hence $\max F \ge \sqrt{(4^{d_0} - 1)/(3 d_0)}$ where $d_0 = \lceil \delta |F| \rceil$.

## Files

- [`PROOF.md`](PROOF.md) — full proofs, literature context, and exact status labels.
- [`verify_774.py`](verify_774.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`../lean/Erdos774.lean`](../lean/Erdos774.lean) — pure Lean 4 (`v4.37.1`, zero mathlib, `0 sorry`, `0 native_decide`) formalization of the greedy recurrence AND zero-hypothesis proofs of `2^d - 1 ≤ ∑ D` and `4^d - 1 ≤ 3 * ∑ a^2 ≤ 3 * d * M^2` directly from `IsDissociated`.
- [`SUBMISSION_774.md`](SUBMISSION_774.md) — submission summary (with honest prior-literature notice) and AI attribution.

## Run Verification

```bash
python verify_774.py
cd ../lean && lake build
```
