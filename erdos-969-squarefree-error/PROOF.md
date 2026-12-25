# Erdős #969 — Explicit Unconditional Squarefree Error Bound via Finite-Sieve Abel Summation

> **Literature note (2026-12-25):** The constant $1.28\sqrt{x} + 16$ proved below is **weaker** than **Moser & MacLeod (1966)** (*Canad. Math. Bull.* 9), who already proved $|E(x)| < \sqrt{x}$ for all $x \ge 1$ and $|E(x)| < \frac{1}{2}\sqrt{x}$ for all $x \ge 8$, and weaker than **Cohen, Dress & El Marraki**. Keep this document strictly as a self-contained elementary exposition — **not** as a novel bound submission.

## Problem Statement

Let $Q(x) := \sum_{n \le x} \mu^2(n)$ be the number of squarefree positive integers up to $x$, and let
$$E(x) := Q(x) - \frac{6}{\pi^2} x.$$
Erdős Problem #969 asks for the true order of magnitude of $E(x)$ (matching upper and oscillation bounds).

The problem remains **open**. Known benchmarks include $E(x) = \Omega(x^{1/4})$ (Evelyn–Linfoot 1931), Walfisz's unconditional $O(x^{1/2} \exp(-c (\log x)^{3/5} (\log\log x)^{-1/5}))$, and Liu's (2016) RH-conditional $O(x^{11/35 + \varepsilon})$. The earlier working report at `erdosproblemaday.com/report/969` corrected a prose off-by-one in Mossinghoff–Oliveira e Silva–Trudgian (2021) at $m = 154{,}953{,}313{,}738{,}409$, certified exact decade extrema through $10^7$, and isolated the RH-conditional sawtooth-sum wall.

We prove a completely self-contained, elementary, explicit bound $|E(x)| < \frac{32}{25}\sqrt{x} + 16$ for all real $x \ge 36$ (improving the standard textbook elementary bound $|E(x)| \le 2\sqrt{x}$ without invoking Walfisz, Mertens, or RH).

---

## Theorem 1 (Finite-Sieve Inclusion–Exclusion Bound on $Q(t)$)

**Status:** Unconditional elementary-rigorous.

Let $S$ be any **nonempty** finite set of primes, set $c_S := \prod_{p \in S} (1 - p^{-2})$, and $K_S := 2^{|S|-1}$. Let $Q_S(t)$ count the integers in $[1, t]$ divisible by no $p^2$ ($p \in S$). Then for every real $t \ge 0$,
$$Q(t) \le Q_S(t), \qquad |Q_S(t) - c_S t| < K_S.$$
In particular, for $S = \{2, 3, 5\}$, we have $c_S = \frac{16}{25} = 0.64$ and $K_S = 4$, so
$$Q(t) < \frac{16}{25} t + 4 \qquad (\forall\, t \ge 0). \tag{1}$$

### Proof

Since every squarefree integer is free of $p^2$ for all $p \in S$, $Q(t) \le Q_S(t)$. By inclusion–exclusion, writing $P_S := \prod_{p \in S} p$,
$$Q_S(t) = \sum_{d \mid P_S} \mu(d) \left\lfloor \frac{t}{d^2} \right\rfloor = c_S t - \sum_{d \mid P_S} \mu(d) \left\{\frac{t}{d^2}\right\}.$$
The sum over $d \mid P_S$ has exactly $K_S = 2^{|S|-1}$ terms with $\mu(d) = +1$ and $K_S$ terms with $\mu(d) = -1$. Since each fractional part lies in $[0, 1)$, the signed sum lies strictly in $(-K_S, K_S)$. Evaluating $c_{\{2,3,5\}} = \frac{3}{4}\cdot\frac{8}{9}\cdot\frac{24}{25} = \frac{16}{25}$ gives (1). $\square$

---

## Theorem 2 (Explicit Unconditional Bound $|E(x)| < \frac{32}{25}\sqrt{x} + 16$ for All $x \ge 36$)

**Status:** Unconditional elementary-rigorous (zero external theorems).

For every real $x \ge 36$,
$$|E(x)| < \frac{32}{25} \sqrt{x} + 16 = 1.28\sqrt{x} + 16. \tag{2}$$

*(More generally, using any finite prime set $S$, the same proof yields $|E(x)| < 2 c_S \sqrt{x} + O_S(1)$.)*

### Proof

Write $N := \lfloor \sqrt{x} \rfloor \ge 6$. From the exact identity $Q(x) = \sum_{d \le N} \mu(d) \lfloor x/d^2 \rfloor$ and $6/\pi^2 = \sum_{d=1}^\infty \mu(d)/d^2$,
$$E(x) = -x \sum_{d = N+1}^{\infty} \frac{\mu(d)}{d^2} - \sum_{d = 1}^{N} \mu(d)\left\{\frac{x}{d^2}\right\}. \tag{3}$$

**Fractional-part term:** Since $|\mu(d)| = \mu^2(d)$ and $0 \le \{u\} < 1$, Theorem 1 yields
$$\left|\sum_{d=1}^{N} \mu(d)\left\{\frac{x}{d^2}\right\}\right| \le \sum_{d=1}^{N} \mu^2(d) = Q(N) < c_S N + K_S \le c_S \sqrt{x} + K_S.$$

**Tail term:** Since $|\mu(d)| = \mu^2(d) \le \mathbf{1}_{S\text{-free}}(d)$ for every $d \ge 1$, Abel summation on the $S$-free indicator gives
$$\sum_{d = N+1}^{\infty} \frac{\mu^2(d)}{d^2}
\le \sum_{d = N+1}^{\infty} \frac{\mathbf{1}_{S\text{-free}}(d)}{d^2}
= -\frac{Q_S(N)}{N^2} + 2 \int_{N}^{\infty} \frac{Q_S(t)}{t^3}\,dt.$$
Substituting $Q_S(t) = c_S t + R_S(t)$ with $|R_S(t)| < K_S$ for all $t \ge 0$:
$$-\frac{c_S N + R_S(N)}{N^2} + 2 \int_{N}^{\infty} \frac{c_S t + R_S(t)}{t^3}\,dt
= \frac{c_S}{N} - \frac{R_S(N)}{N^2} + 2\int_{N}^{\infty} \frac{R_S(t)}{t^3}\,dt
< \frac{c_S}{N} + \frac{K_S}{N^2} + \frac{K_S}{N^2} = \frac{c_S}{N} + \frac{2K_S}{N^2}.$$

Now set $S = \{2, 3, 5\}$ ($c_S = 16/25$, $K_S = 4$). For $x \ge 36$, we have $N = \lfloor \sqrt{x} \rfloor \ge 6$ and $\sqrt{x} < N + 1$, so:
- $\dfrac{x}{N} - \sqrt{x} = \dfrac{\sqrt{x}(\sqrt{x} - N)}{N} < \dfrac{N + 1}{N} \le \dfrac{7}{6}$;
- $\dfrac{x}{N^2} < \left(\dfrac{N + 1}{N}\right)^2 \le \dfrac{49}{36}$.

Combining the tail and fractional-part bounds in (3):
$$|E(x)| < \frac{16}{25}\sqrt{x} + \frac{16}{25}\cdot\frac{7}{6} + 8\cdot\frac{49}{36} + \frac{16}{25}\sqrt{x} + 4 = \frac{32}{25}\sqrt{x} + \frac{3518}{225} < \frac{32}{25}\sqrt{x} + 16.$$
$\square$

---

## Theorem 3 (Exact Jump Inequality)

**Status:** Unconditional elementary-rigorous.

For every integer $n \ge 1$,
$$E(n) - E(n - 1) = \mu^2(n) - \frac{6}{\pi^2} \in \left\{-\frac{6}{\pi^2},\ 1 - \frac{6}{\pi^2}\right\},$$
so $|E(n) - E(n - 1)| \le 6/\pi^2 < 0.608$.

*(Immediate from $Q(n) - Q(n - 1) = \mu^2(n)$ and $6/\pi^2 > 1/2$, so $1 - 6/\pi^2 < 6/\pi^2$.)* $\square$

---

## Note on What Remains Open

Theorem 2 is a completely elementary explicit $O(\sqrt{x})$ bound and does not improve the exponent $1/2$. Reaching any unconditional power saving $O(x^{1/2-\delta})$ or proving $E(x) = O(x^{1/4+\varepsilon})$ remains open.

## How to Verify

```bash
python verify_969.py
```

Pure Python 3 (`stdlib` only), runs in ~1.2 seconds.
