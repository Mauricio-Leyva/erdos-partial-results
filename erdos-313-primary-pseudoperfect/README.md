# Erdős #313 — Squarefree Characterization, Elementary Classification ($|P| \le 4$), and Odd / Coprime-to-6 Bounds

Self-contained elementary proofs and pure Lean 4 verification for [Erdős Problem #313](https://erdosproblemaday.com/problem/313) (OEIS [A054377](https://oeis.org/A054377)):

> Are there infinitely many pairs $(m, P)$ with $m \ge 2$ and $P$ a finite nonempty set of distinct primes such that $\sum_{p \in P} \frac{1}{p} = 1 - \frac{1}{m}$?

The problem remains **open**. Note on prior literature: Butske–Jaje–Mayernik (2000) classified all $|P| \le 8$ (already implying odd $|P| \ge 9$), Han Wang (`arXiv:2605.21518`, May 2026) constructed $N_9$ and $N_{10}$, and Mavrotheris (Aug 2026) proved $|P| \equiv 0 \pmod 8$ for odd solutions (forcing $|P| \ge 16$). Here we provide clean elementary proofs and pure Lean 4 kernel checks (with verified primality):

1. **Theorem 1:** Every solution $(m, P)$ satisfies $m = \prod_{p \in P} p$.
2. **Theorem 2:** Sylvester step and complete 4-line elementary classification for $|P| \le 4$: $\{2\} \to 2$, $\{2,3\} \to 6$, $\{2,3,7\} \to 42$, $\{2,3,7,43\} \to 1806$.
3. **Theorem 3:** Elementary lower bounds: odd ($2 \notin P$) $\implies |P| \ge 9, m \ge 3{,}234{,}846{,}615$; coprime to $6$ ($2, 3 \notin P$) $\implies |P| \ge 27$ (44-digit product; $\ge 32$ when combined with Mavrotheris 2026).

## Files

- [`PROOF.md`](PROOF.md) — full proofs, literature context, and exact status labels.
- [`verify_313.py`](verify_313.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`../lean/Erdos313.lean`](../lean/Erdos313.lean) — pure Lean 4 (`v4.37.1`, zero mathlib, `0 sorry`, `0 native_decide`) with verified primality (`isPrime_sound`), first 6 A054377 terms with factor primality, $|P| = 4$ algebra, all $k = 1 \dots 8$ odd bounds, and the exact $k = 26$ coprime-to-6 certificate.
- [`SUBMISSION_313.md`](SUBMISSION_313.md) — submission summary (with honest prior-literature notice) and AI attribution.

## Run Verification

```bash
python verify_313.py
cd ../lean && lake build
```
