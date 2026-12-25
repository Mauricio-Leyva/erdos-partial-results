# Erdős #830 — Euler–Thābit Obstructions, Opposite-Parity Structure, and Abundancy Bounds

Partial result on [Erdős Problem #830](https://erdosproblemaday.com/problem/830):

> Are there infinitely many amicable pairs $(a, b)$ with $\sigma(a) = \sigma(b) = a + b$?

The full problem remains **open**. Building on `erdosproblemaday.com/report/830`, we prove three self-contained elementary structural theorems:

1. **Theorem 1 (Euler–Thābit modular obstructions):** In Euler's generalized rule ($f = 2^{n-m} + 1$), $m$ and $n$ must have opposite parity (mod $3$ forces $3 \mid p$ or $3 \mid r$ otherwise). In the classical Thābit rule ($f = 3$), primes $5, 7$ kill $8/12$ of all exponents $n \ge 3$ (leaving only $n \equiv 4, 7, 8, 11 \pmod{12}$), and primes $5, 7, 11, 13$ together leave only $12/60 = 1/5$ of all exponents.
2. **Theorem 2 (Opposite-parity structure):** For any amicable pair $(a, b)$ with $a$ even and $b$ odd, $a \in \{k^2, 2k^2\}$, $b = v^2$, and $4 \mid a \iff \#\{p \equiv 1 \pmod{4} : v_p(b) \equiv 2 \pmod{4}\}$ is even.
3. **Theorem 3 (Abundancy-product identity & prime-power $b$ bounds):** $(I(a)-1)(I(b)-1) = 1$, $I(a)I(b) = I(a)+I(b) > 4$, and if $b = q^e$ ($q$ odd prime), then $I(a) > q$, forcing $\omega(a) \ge \omega_{\min}(q)$ and $P^+(a) \ge P_{\min}(q)$.

## Files

- [`PROOF.md`](PROOF.md) — full proofs and exact status labels.
- [`verify_830.py`](verify_830.py) — standalone pure-Python (`stdlib`-only) verifier (`< 0.1 s`).
- [`SUBMISSION_830.md`](SUBMISSION_830.md) — ready-to-paste submission summary and AI attribution.

## Run Verification

```bash
python verify_830.py
```
