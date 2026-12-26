# Erdős #1053 — Exponential Bound on $P^+(n)$ and Odd $k$-Perfect Structure

> **Public review (`VERIFIED`, 2026-12-26):** https://erdosproblemaday.com/submission/xagb4s

Partial result on [Erdős Problem #1053](https://erdosproblemaday.com/problem/1053):

> For multiply-perfect numbers $\sigma(n) = k n$, must $k = o(\log\log n)$?

The full problem remains **open**. Building on `erdosproblemaday.com/report/1053`, we prove three self-contained partial results:

1. **Theorem 1 (Exponential lower bound on $P^+(n)$, modulo Rosser–Schoenfeld 1962 Thm 8):** For every $n$ with $\sigma(n) = k n$ and $k \ge 9$,
   $$P^+(n) > \exp\!\left(\frac{K + \sqrt{K^2 - 2}}{2}\right) > \exp\!\left(e^{-\gamma} k - \frac{1}{e^{-\gamma} k}\right), \qquad K = e^{-\gamma} k,$$
   with an extra factor $q/(q-1)$ on $K$ whenever $k \ge 11$ (or $P^+(n) \ge 286$) and $q \le P^+(n)$ is the smallest prime not dividing $n$. (Improves $P^+(n) > k$ from `report/1053`.)
2. **Theorem 2 (Exact $\omega_{\min}(k)$, $P_{\min}(k)$ tables & odd transfer):** Exact rational verification for $2 \le k \le 12$, plus $\omega_{\min}^{\text{odd}}(k) = \omega_{\min}(2k) - 1$ and $P_{\min}^{\text{odd}}(k) = P_{\min}(2k)$. In particular, any $12$-perfect number satisfies $\omega(n) \ge 142$, $P^+(n) \ge 821$, and $n > 10^{338}$.
3. **Theorem 3 (Generalized Euler $2$-adic structure):** Unconditional classification of odd $n$ with $\sigma(n) = k n$ for $k$ odd ($n = m^2$), $k \equiv 2 \pmod{4}$ ($n = q^e m^2$, $q \equiv e \equiv 1 \pmod{4}$), and $k \equiv 4 \pmod{8}$.

## Files

- [`PROOF.md`](PROOF.md) — complete proofs and status labels.
- [`verify_1053.py`](verify_1053.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`SUBMISSION_1053.md`](SUBMISSION_1053.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_1053.py
```
