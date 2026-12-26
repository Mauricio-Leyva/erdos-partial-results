# Erdős #774 — Quantitative Greedy & Scale Bounds for Proportionately Dissociated Sets

Partial result on [Erdős Problem #774](https://erdosproblemaday.com/problem/774):

> Is every infinite proportionately dissociated set $A \subset \mathbb{N}$ a finite union of dissociated sets?

The problem remains **open**. Building on the finite obstruction framework of `erdosproblemaday.com/report/774`, we prove two unconditional quantitative bounds for every finite nonempty $F \subset \mathbb{N}$ with $\rho(F) \ge \delta \in (0, 1)$:

1. **Theorem 1 (Greedy upper bound on $\chi_d(F)$):**
   $$\chi_d(F) \le \left\lceil \frac{\ln |F|}{\ln(1/(1-\delta))} \right\rceil + 1 \le \frac{\ln |F|}{\delta} + 2,$$
   so any finite set with $\rho(F) \ge \delta$ and $\chi_d(F) \ge t$ satisfies $|F| \ge (1-\delta)^{-(t-1)} \ge e^{\delta(t-1)}$.
2. **Theorem 2 (Exponential scale lower bound):** Every finite dissociated set $D$ of size $d$ with $M = \max D$ satisfies $2^d - 1 \le d \cdot M$, forcing
   $$\max F \ge \frac{2^{\delta |F|} - 1}{|F|}.$$

## Files

- [`PROOF.md`](PROOF.md) — full proofs and exact status labels.
- [`verify_774.py`](verify_774.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`../lean/Erdos774.lean`](../lean/Erdos774.lean) — pure Lean 4 (`v4.37.1`, no mathlib) formalization of the greedy step inequality and `2^d - 1 ≤ d * M` arithmetic core.
- [`SUBMISSION_774.md`](SUBMISSION_774.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_774.py
cd ../lean && lake build
```
