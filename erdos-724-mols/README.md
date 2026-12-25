# Erdős #724 — Abelian DM Obstruction, MacNeish Threshold, and Upper Bounds

Partial result on [Erdős Problem #724](https://erdosproblemaday.com/problem/724):

> Is the maximum number of MOLS of order $n$, $f(n)$, at least $c \sqrt{n}$ for all sufficiently large $n$?

The full problem remains **open**. Building on `erdosproblemaday.com/report/724`, we prove three self-contained structural results:

1. **Theorem 1 (Cyclic Sylow-$2$ obstruction for abelian DMs):** $s(G) = 0$ iff $|G|$ is odd or the Sylow $2$-subgroup of $G$ is non-cyclic; no abelian group with nontrivial cyclic Sylow $2$-subgroup (in particular every $n \equiv 2 \pmod{4}$) admits an $(n, k, 1)$-DM for $k \ge 3$. Sharpness is shown by an explicit verified $(12, 3, 1)$-DM and pair of MOLS over $\mathbb{Z}_2^2 \times \mathbb{Z}_3$.
2. **Theorem 2 (MacNeish threshold):** For all $n \ge 4$, $M(n) = \min_{p^a \parallel n}(p^a - 1) \ge \sqrt{n}$ iff $n$ is a prime power; otherwise $M(n) < \sqrt{n} - 1$.
3. **Theorem 3 (Upper bound $f(n) \le n - 3$, and $\le n - 4$ for $n > 4$):** Modulo Bruck–Ryser (1949) and $d = 1$ completion ($d = 2$, Shrikhande 1961, for $n > 4$), every $n > 4$ with $n \equiv 1, 2 \pmod{4}$ not a sum of two squares satisfies $f(n) \le n - 4$ ($20$ orders in $(4, 100]$ verified).

## Files

- [`PROOF.md`](PROOF.md) — full proofs and exact status labels.
- [`verify_724.py`](verify_724.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`SUBMISSION_724.md`](SUBMISSION_724.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_724.py
```
