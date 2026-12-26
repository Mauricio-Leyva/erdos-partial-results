# Erdős #345 — Prime-Power $\{0, 1\}$-Modulus Obstructions and Anti-Mean Modular Counting Lower Bounds for Thresholds of Completeness $T(n^k)$

## Problem Statement

Let $A \subseteq \mathbb{N}_{>0}$ be a complete sequence, and define its **threshold of completeness** $T(A)$ to be the least integer $m \ge 1$ such that every integer $n \ge m$ belongs to the finite subset-sum set $P(A) = \bigl\{\sum_{a \in B} a : B \subseteq A \text{ finite}\bigr\}$. For each $k \ge 1$, Sprague (1948) proved that $\{1^k, 2^k, 3^k, \dots\}$ is complete; OEIS [A001661](https://oeis.org/A001661) lists $T(n^k) - 1$:
$$T(n^2) - 1 = 128,\quad T(n^3) - 1 = 12{,}758,\quad T(n^4) - 1 = 5{,}134{,}240,\quad T(n^5) - 1 = 67{,}898{,}771,$$
$$T(n^6) - 1 = 11{,}146{,}309{,}947,\quad T(n^7) - 1 = 766{,}834{,}015{,}734,\quad T(n^8) - 1 = 4{,}968{,}618{,}780{,}985{,}762.$$
**Erdős Problem #345** asks whether there are infinitely many $k$ such that $T(n^k) > T(n^{k+1})$. The problem remains **open** (with `0` prior submissions on `erdosproblemaday.com` and `NO PROGRESS` in the site's early run).

Erdős and Graham heuristically noted that exponents such as $k = 2^t$ exhibit severe residue-class restrictions that inflate $T(n^k)$ relative to neighboring odd exponents. Here we prove three unconditional quantitative lower-bound theorems—all **fully formalized end-to-end directly from `IsThreshold` in pure Lean 4** (`lean/Erdos345.lean`, zero mathlib, `0 sorry`, `0 native_decide`)—and prove that for every power of two $k = 2^t$ ($t \ge 2$), combining the $2$-adic $\{0, 1\}$-modulus $q = 4k = 2^{t+2}$ with an **anti-mean residue-class pigeonhole argument** inflates the universal counting lower bound by a super-polynomial factor $\exp\bigl(\Omega(k / (\log k)^2)\bigr)$ (reaching $> 3.7 \times 10^6\times$ by $k = 64$).

---

## Theorem 1 (Universal Counting Lower Bound)

**Status:** Unconditional, **fully formalized end-to-end in pure Lean 4** (`Erdos345.counting_lower_bound` in `lean/Erdos345.lean`).

For every integer $k \ge 1$ and every integer $m \ge 1$,
$$T(n^k) \ge (m + 1)^k - 2^m + 1. \tag{1}$$

### Proof

Every integer $x$ with $T(n^k) \le x \le (m + 1)^k - 1$ must be a nonempty sum of distinct positive $k$-th powers, none of which can exceed $m^k$ (since $(m+1)^k > x$). Hence all $\max\bigl(0, (m+1)^k - T(n^k)\bigr)$ integers in $\{T(n^k), \dots, (m+1)^k - 1\}$ lie among the $2^m - 1$ nonempty subset sums of $\{1^k, \dots, m^k\}$. By pigeonhole, $(m+1)^k - T(n^k) \le 2^m - 1$, yielding (1). $\square$

---

## Theorem 2 (Exact Prime-Power $\{0, 1\}$-Modulus Minimum-Sum Obstruction)

**Status:** Unconditional, **fully formalized end-to-end in pure Lean 4** (`Erdos345.isZeroOneMod_pow2`, `Erdos345.zero_one_mod_not_sum`, `Erdos345.zero_one_mod_min_sum_bound`, `Erdos345.k4_threshold_lb` in `lean/Erdos345.lean`).

Call a pair $(p, q)$ ($p, q \ge 2$) a **$\{0, 1\}$-modulus** for $k$-th powers if every integer $x \ge 1$ satisfies
$$x^k \equiv \begin{cases} 0 \pmod q & \text{if } p \mid x, \\ 1 \pmod q & \text{if } p \nmid x. \end{cases} \tag{2}$$
In particular, any prime power $q = p^e$ with $\lambda(p^e) \mid k$ and $e \le k$ is a $\{0, 1\}$-modulus for $k$-th powers; for every $k = 2^t$ ($t \ge 2$), $(p, q) = (2, 2^{t+2}) = (2, 4k)$ is a $\{0, 1\}$-modulus (`isZeroOneMod_pow2`).

Let $u_1 < u_2 < \cdots$ be the positive integers not divisible by $p$, and set $S(p, k, q - 1) := \sum_{j=1}^{q-1} u_j^k$. Whenever $S(p, k, q - 1) \ge q$, the integer
$$X(p, k, q) := S(p, k, q - 1) - q$$
is **not** a sum of distinct positive $k$-th powers, and therefore
$$T(n^k) \ge \sum_{j=1}^{q-1} u_j^k - q + 1. \tag{3}$$

### Proof

By (2), any sum of distinct $k$-th powers $\sum_{x \in B} x^k$ is congruent modulo $q$ to the number of elements of $B$ not divisible by $p$. Since $S(p, k, q - 1) \equiv q - 1 \pmod q$, we have $X(p, k, q) \equiv q - 1 \pmod q$. Any representation of $X(p, k, q)$ as a sum of distinct positive $k$-th powers must therefore use $r \equiv q - 1 \pmod q$ distinct terms coprime to $p$, forcing $r \ge q - 1$. The smallest possible sum of $q - 1$ distinct positive $k$-th powers coprime to $p$ is $S(p, k, q - 1) > X(p, k, q)$, a contradiction.

For $k = 2^t$ ($t \ge 2$) and $q = 4k = 2^{t+2}$, this gives:
- $k = 4, q = 16$: $T(n^4) \ge \sum_{j=1}^{15} (2j-1)^4 - 15 = 2{,}420{,}992$ (`k4_threshold_lb` in Lean; exact $T(n^4) = 5{,}134{,}241$; $70.7\times$ above Theorem 1's $34{,}240$).
- $k = 8, q = 32$: $T(n^8) \ge \sum_{j=1}^{31} (2j-1)^8 - 31 = 749{,}715{,}611{,}669{,}504$ (exact $T(n^8) = 4{,}968{,}618{,}780{,}985{,}763$; $100.2\times$ above Theorem 1's $7.48 \times 10^{12}$).
- $k = 16, q = 64$: $T(n^{16}) \ge 1.491 \times 10^{34}$ ($69.6\times$ above Theorem 1's $2.14 \times 10^{32}$). $\square$

---

## Theorem 3 (Anti-Mean Modular Counting Bound & Super-Polynomial $2^t$ Inflation)

**Status:** Finite theorem (4) **fully formalized end-to-end in pure Lean 4** (`Erdos345.powerSubsetSums_mod_count` and `Erdos345.anti_mean_modular_counting_bound` in `lean/Erdos345.lean`); asymptotic inflation Corollary (5) unconditional elementary-rigorous (via Hoeffding's inequality).

Let $(p, q)$ be a $\{0, 1\}$-modulus for $k$-th powers. For any integer $m \ge 1$, let $m_0 := \lfloor m / p \rfloor$, $m_1 := m - m_0$, and for any residue $r \in \{0, 1, \dots, q - 1\}$ define
$$R_q(m_1, r) := \sum_{\substack{0 \le j \le m_1 \\ j \equiv r \pmod q}} \binom{m_1}{j}, \qquad B(m, p, q, r) := 2^{m_0} R_q(m_1, r).$$
Let $L \le (m + 1)^k - 1$ be any nonnegative integer with $L \equiv r \pmod q$ (in particular, the largest such integer $L = (m+1)^k - 1 - (((m+1)^k - 1 - r) \bmod q)$). Then
$$T(n^k) \ge L - B(m, p, q, r) \cdot q + 1. \tag{4}$$

### Proof

Every integer $x \in [T(n^k), L]$ with $x \equiv r \pmod q$ satisfies $x < (m + 1)^k$, so any representation of $x$ as a sum of distinct positive $k$-th powers uses only elements of $\{1^k, \dots, m^k\}$. By (2), a subset $S \subseteq \{1, \dots, m\}$ has $\sum_{a \in S} a^k \equiv r \pmod q$ if and only if $|S \cap \{a : p \nmid a\}| \equiv r \pmod q$. Choosing the $p$-divisible subset freely ($2^{m_0}$ ways) and the coprime subset of size $\equiv r \pmod q$ ($R_q(m_1, r)$ ways) shows that the list of all $2^m$ subset sums of $\{1^k, \dots, m^k\}$ contains **exactly** $B = 2^{m_0} R_q(m_1, r)$ entries congruent to $r \pmod q$ (`powerSubsetSums_mod_count`).

If $L \ge T(n^k)$, the arithmetic progression ending at $L$ with step $q$ and starting at $S_0 := L - \lfloor (L - T(n^k))/q \rfloor q \ge T(n^k)$ consists of $\lfloor (L - T(n^k))/q \rfloor + 1$ distinct integers in $[T(n^k), L]$, all congruent to $r \pmod q$ and all representable. Pigeonhole yields $\lfloor (L - T(n^k))/q \rfloor + 1 \le B$, hence $L - T(n^k) < B \cdot q$, i.e., $T(n^k) \ge L - B \cdot q + 1$. $\square$

### Corollary 4 (Quantitative $\exp\bigl(\Omega(k/(\log k)^2)\bigr)$ Inflation for $k = 2^t$)

For $k = 2^t$ ($t \ge 2$) and $(p, q) = (2, 4k)$, let $m_{\text{plain}}(k) = (1 + o(1)) k \log_2 k$ maximize the plain counting bound $C_{\text{plain}}(k) := \max_m ((m+1)^k - 2^m + 1)$. Choosing the **anti-mean residue**
$$r^* := \bigl(\lfloor m_1 / 2 \rfloor + 2k\bigr) \bmod 4k$$
ensures that every $j \equiv r^* \pmod{4k}$ satisfies $|j - m_1 / 2| \ge 2k - 1$. By Hoeffding's inequality for $\mathrm{Bin}(m_1, 1/2)$,
$$R_{4k}(m_1, r^*) \le 2^{m_1 + 1} \exp\!\left(-\frac{2 (2k - 1)^2}{m_1}\right) = 2^{m_1 + 1} \exp\!\left(-\frac{(16 - o(1)) k^2}{m}\right).$$
Consequently, setting $m = m_{\text{plain}}(k) + \Delta m$ with $\Delta m = \bigl\lfloor \frac{16 k^2}{m_{\text{plain}} \ln 2} - O(\log k) \bigr\rfloor = \Theta\!\left(\frac{k}{\log k}\right)$ keeps $B(m, 2, 4k, r^*) \cdot 4k \le \frac{1}{2}(m+1)^k$, multiplying the lower bound over $C_{\text{plain}}(k)$ by
$$\left(1 + \frac{\Delta m}{m_{\text{plain}}}\right)^k = \exp\!\left(\Omega\!\left(\frac{k}{(\log k)^2}\right)\right). \tag{5}$$

#### Exact Integer Comparison for $k = 2^t$ ($t = 2 \dots 6$, from `verify_345.py`)

| $k = 2^t$ | $q = 4k$ | Theorem 1 (plain counting) | Theorem 2 (min-sum mod $q$) | Theorem 3 (anti-mean mod $q$) | Boost over Theorem 1 |
|---:|---:|---:|---:|---:|---:|
| 4 | 16 | $3.42 \times 10^{4}$ ($m=14$) | **$2.42 \times 10^{6}$** | $7.07 \times 10^{5}$ ($m=28, r=15$) | **$70.7\times$** (Thm 2) / $20.7\times$ (Thm 3) |
| 8 | 32 | $7.48 \times 10^{12}$ ($m=41$) | **$7.50 \times 10^{14}$** | $4.76 \times 10^{14}$ ($m=68, r=1$) | **$100.2\times$** (Thm 2) / $63.7\times$ (Thm 3) |
| 16 | 64 | $2.14 \times 10^{32}$ ($m=106$) | $1.49 \times 10^{34}$ | **$8.81 \times 10^{34}$** ($m=152, r=6$) | **$411\times$** |
| 32 | 128 | $7.56 \times 10^{76}$ ($m=253$) | $3.46 \times 10^{77}$ | **$9.74 \times 10^{80}$** ($m=340, r=21$) | **$12{,}885\times$** |
| 64 | 256 | $1.31 \times 10^{177}$ ($m=586$) | $7.53 \times 10^{173}$ | **$4.94 \times 10^{183}$** ($m=742, r=57$) | **$3.79 \times 10^{6}\times$** |

*(Theorem 2 dominates for $k \in \{4, 8\}$ where $8k \gtrsim k \log_2 k$; Theorem 3 overtakes both Theorem 1 and Theorem 2 starting at $k = 16$ and grows super-polynomially faster than both for all $k = 2^t \ge 16$.)*

---

## How to Verify

```bash
python verify_345.py
cd ../lean && lake build
```
