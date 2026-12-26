# Erdős #313 — Squarefree Characterization, Small-Support Classification, and Odd Lower Bound

Partial result on [Erdős Problem #313](https://erdosproblemaday.com/problem/313) (OEIS [A054377](https://oeis.org/A054377)):

> Are there infinitely many pairs $(m, P)$ with $m \ge 2$ and $P$ a finite nonempty set of distinct primes such that $\sum_{p \in P} \frac{1}{p} = 1 - \frac{1}{m}$?

The problem remains **open** (cf. Han Wang, `arXiv:2605.21518`, May 2026). We prove three unconditional elementary results:

1. **Theorem 1:** Every solution $(m, P)$ satisfies $m = \prod_{p \in P} p$ (squarefree, prime factors exactly $P$).
2. **Theorem 2:** Sylvester step ($m+1$ prime $\implies$ $(m(m+1), P \cup \{m+1\})$) and complete classification for $|P| \le 3$: $\{2\} \to 2$, $\{2,3\} \to 6$, $\{2,3,7\} \to 42$.
3. **Theorem 3:** Every **odd** primary pseudoperfect number requires $|P| \ge 9$ and $m \ge 3{,}234{,}846{,}615$.

## Files

- [`PROOF.md`](PROOF.md) — full proofs and exact status labels.
- [`verify_313.py`](verify_313.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`../lean/Erdos313.lean`](../lean/Erdos313.lean) — pure Lean 4 (`v4.37.1`, no mathlib) verification of the Sylvester identity, the $k = 8$ odd-prime bound, and the first 6 terms of A054377.
- [`SUBMISSION_313.md`](SUBMISSION_313.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_313.py
cd ../lean && lake build
```
