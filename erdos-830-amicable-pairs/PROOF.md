# Erdős #830 — Modular Obstructions for Euler–Thābit Rules, Opposite-Parity Structure, and Abundancy-Product Bounds

## Problem Statement

A pair of positive integers $(a, b)$ is **amicable** if $\sigma(a) = \sigma(b) = a + b$ (usually with $a < b$; as noted in `erdosproblemaday.com/report/830`, the literal wording also includes perfect numbers $a = b$). Erdős Problem #830 asks whether there are infinitely many amicable pairs (and whether $A(x) > x^{1-o(1)}$).

The problem remains **open**. The working report at `erdosproblemaday.com/report/830` certified exact counts through $10^8$ ($231$ distinct pairs plus $5$ perfect diagonals), gave an aliquot-cycle reduction, and diagnosed the Thābit simultaneous-primality wall.

We prove three self-contained elementary structural theorems.

---

## Theorem 1 (Modular Obstructions in Euler's Generalized Rule and Thābit's Rule)

**Status:** Unconditional elementary-rigorous.

Recall **Euler's generalized rule**: for integers $1 \le m < n$, put $f := 2^{n-m} + 1$ and
$$p := 2^m f - 1, \qquad q := 2^n f - 1, \qquad r := 2^{n+m} f^2 - 1.$$
If $p, q, r$ are all prime, then $(2^n p q,\, 2^n r)$ is a distinct amicable pair. (When $n = m + 1$, $f = 3$, this is Thābit ibn Qurra's rule.)

1. **Euler parity obstruction ($\bmod\, 3$):** In Euler's rule, $m$ and $n$ **must have opposite parity** ($n - m$ odd, so $3 \mid f$). Otherwise:
   - if $m, n$ are both even, $3 \mid r$ and $r \ge 2^6 \cdot 25 - 1 = 1599 > 3$;
   - if $m, n$ are both odd, $3 \mid p$ and $p \ge 2 \cdot 5 - 1 = 9 > 3$.
2. **Exact Thābit surviving density ($\bmod\, 5, 7, 11, 13$):** In the classical Thābit rule ($f = 3$), for every $n \ge 3$:
   - $n \equiv 1 \pmod{4} \implies 5 \mid q$ ($q > 5$), and $n \equiv 2 \pmod{4} \implies 5 \mid p$ ($p > 5$);
   - $n \equiv 0 \pmod{3} \implies 7 \mid r$ ($r > 7$);
   - $n \equiv 2 \pmod{10} \implies 11 \mid q$ ($q > 11$), and $n \equiv 3 \pmod{10} \implies 11 \mid p$ ($p = 11$ at $n = 3$, where $7 \mid r = 287$, and $p > 11$ for $n \ge 13$);
   - $n \equiv 8 \pmod{12} \implies 13 \mid q$ ($q > 13$), and $n \equiv 9 \pmod{12} \implies 13 \mid p$ ($p > 13$).

   Thus from primes $5, 7$ alone, only **$4/12 = 1/3$** of all exponents $n \ge 3$ survive — namely $n \equiv 4, 7, 8, 11 \pmod{12}$. Including primes $11$ and $13$, only **$12/60 = 1/5$** of all exponents $n \ge 3$ survive modulo $60$.

### Proof

**(1)** If $n - m$ is even, then $2^{n-m} \equiv 1 \pmod{3}$, so $f \equiv 2 \pmod{3}$ and $f^2 \equiv 1 \pmod{3}$. If $m, n$ are both even, $2^{n+m} \equiv 1 \pmod{3}$, so $r \equiv 1 \cdot 1 - 1 = 0 \pmod{3}$. If $m, n$ are both odd, $2^m \equiv 2 \pmod{3}$, so $p \equiv 2 \cdot 2 - 1 = 3 \equiv 0 \pmod{3}$.

**(2)** For $f = 3$, $p = 3 \cdot 2^{n-1} - 1$, $q = 3 \cdot 2^n - 1$, $r = 9 \cdot 2^{2n-1} - 1$:
- $\bmod\, 5$ ($\operatorname{ord}_5(2) = 4$): $n \equiv 1 \pmod{4} \implies q \equiv 3\cdot 2 - 1 = 5 \equiv 0$; $n \equiv 2 \pmod{4} \implies p \equiv 3\cdot 2 - 1 = 5 \equiv 0$.
- $\bmod\, 7$ ($\operatorname{ord}_7(2) = 3$): $n \equiv 0 \pmod{3} \implies 2n - 1 \equiv 2 \pmod{3} \implies 2^{2n-1} \equiv 4 \pmod{7} \implies r \equiv 2\cdot 4 - 1 = 7 \equiv 0$.
- $\bmod\, 11$ ($\operatorname{ord}_{11}(2) = 10$): $n \equiv 2 \pmod{10} \implies q \equiv 3\cdot 4 - 1 = 11 \equiv 0$; $n \equiv 3 \pmod{10} \implies p \equiv 3\cdot 4 - 1 = 11 \equiv 0$.
- $\bmod\, 13$ ($\operatorname{ord}_{13}(2) = 12$): $n \equiv 8 \pmod{12} \implies q \equiv 3\cdot 2^8 - 1 \equiv 3\cdot 9 - 1 = 26 \equiv 0$; $n \equiv 9 \pmod{12} \implies p \equiv 26 \equiv 0$.

All strict inequalities ($p, q, r > \ell$) hold for $n \ge 3$, except $p = 11$ at $n = 3$ (which is already eliminated by $7 \mid r = 287$; at $n = 2$, $p = 5$ gives the first pair $(220, 284)$). Filtering $\{0, \dots, 59\}$ by these congruences leaves exactly $12$ residue classes (`verify_830.py`). $\square$

---

## Theorem 2 (Exact Structure of Opposite-Parity Amicable Pairs)

**Status:** Unconditional elementary-rigorous.

Suppose $(a, b)$ is an amicable pair with **$a$ even and $b$ odd**. Then:
1. $a \in \{k^2,\ 2k^2\}$ (with $a$ even) and $b = v^2$ is an odd square.
2. Letting $N_1(b) := \#\{p \equiv 1 \pmod{4} : v_p(b) \equiv 2 \pmod{4}\}$,
   $$\sigma(a) = \sigma(b) = a + b \equiv 1 + 2 N_1(b) \pmod{4}.$$
3. Consequently, **$4 \mid a$ (i.e., $v_2(a) \ge 2$) if and only if $N_1(b)$ is even**, and **$a \equiv 2 \pmod{4}$ (i.e., $a = 2m^2$ with $m$ odd) if and only if $N_1(b)$ is odd**.

### Proof

Since $a$ is even and $b$ is odd, $\sigma(a) = \sigma(b) = a + b$ is odd. For any prime power $p^e$, $\sigma(2^e) = 2^{e+1} - 1$ is always odd, while for odd $p$, $\sigma(p^e) = 1 + p + \cdots + p^e \equiv e + 1 \pmod{2}$, which is odd iff $e$ is even. Thus every odd prime divides $a$ and $b$ to an even power, proving (1).

For (2), every odd prime $p \mid b$ has even exponent $e = 2t$. If $p \equiv 3 \pmod{4}$, pairing consecutive terms gives $\sigma(p^{2t}) = 1 + p(1+p) + \cdots + p^{2t-1}(1+p) \equiv 1 \pmod{4}$. If $p \equiv 1 \pmod{4}$, $\sigma(p^{2t}) \equiv 2t + 1 = e + 1 \pmod{4}$, which is $3 \pmod{4}$ if $e \equiv 2 \pmod{4}$ and $1 \pmod{4}$ if $e \equiv 0 \pmod{4}$. Multiplying over $p \mid b$ yields (2). Since $b = v^2 \equiv 1 \pmod{4}$, we have $a \equiv 2 N_1(b) \pmod{4}$, giving (3). $\square$

---

## Theorem 3 (Abundancy-Product Identity and Prime-Power Member Bounds)

**Status:** Unconditional elementary-rigorous.

Write $I(m) := \sigma(m)/m$. For every distinct amicable pair $(a, b)$ with $a < b$:
1. $I(a) > 2$, $I(b) < 2$, and
   $$(I(a) - 1)(I(b) - 1) = 1, \qquad I(a) + I(b) = I(a) I(b) > 4.$$
2. If $b = q^e$ ($e \ge 1$) is a power of an odd prime $q$, then $I(b) - 1 < 1/(q - 1)$, forcing $I(a) > q$ and hence
   $$\omega(a) \ge \omega_{\min}(q), \qquad P^+(a) \ge P_{\min}(q),$$
   where $\omega_{\min}(q)$ is the least $m$ with $\prod_{i=1}^m p_i/(p_i - 1) > q$ and $P_{\min}(q) := p_{\omega_{\min}(q)}$ (e.g., $q = 3 \implies \omega(a) \ge 3,\ P^+(a) \ge 5$; $q = 5 \implies \omega(a) \ge 6,\ P^+(a) \ge 13$; $q = 7 \implies \omega(a) \ge 14,\ P^+(a) \ge 43$).

### Proof

From $\sigma(a) = \sigma(b) = a + b$, we get $I(a) - 1 = b/a > 1$ and $I(b) - 1 = a/b < 1$, whose product is $1$. Expanding $(I(a)-1)(I(b)-1)=1$ gives $I(a)I(b) = I(a) + I(b)$, and AM–GM on $b/a + a/b > 2$ (strict since $a < b$) gives $I(a) + I(b) > 4$. If $b = q^e$, then $I(b) - 1 = (q^e - 1)/(q^e(q - 1)) < 1/(q - 1)$, so $I(a) - 1 > q - 1$, i.e., $q < I(a) < \prod_{p \mid a} p/(p-1)$. $\square$

---

## How to Verify

```bash
python verify_830.py
```

Pure Python 3 (`stdlib` only), runs in under 0.1 seconds.
