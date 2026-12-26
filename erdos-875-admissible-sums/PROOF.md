# Erdős #875 — Exact Chain Inequality, Quadratic Growth Barrier, and Infinite-vs-Finite Constant Separation for Admissible Sets

## Problem Statement

Let $A = \{a_1 < a_2 < \cdots\} \subset \mathbb{N}$ be an infinite set of natural numbers, and for each $r \ge 1$ let $S_r$ be the set of all sums of $r$ distinct elements of $A$. Call $A$ **admissible** if the sets $S_r$ ($r \ge 1$) are pairwise disjoint. (Any infinite admissible set automatically satisfies $0 \notin A$, since $a = 0 + a \in S_1 \cap S_2$.)

Erdős Problem #875 asks how slowly an infinite admissible set $A$ can grow, and for which $c$ one can keep $a_{n+1} - a_n \le n^c$. The problem remains **open**.

### Prior Literature Context

- **Finite admissible sets (Erdős #874):** E. G. Straus (1966) proved that any finite admissible set $B \subset \{1, \dots, N\}$ satisfies $|B| < \bigl(\frac{4}{\sqrt{3}} + o(1)\bigr)\sqrt{N}$, and J.-M. Deshouillers and G. A. Freiman (1999) proved the sharp bound $|B| \le 2\sqrt{N + \frac{1}{4}} - 1$ for all sufficiently large $N$ (attained by terminal intervals $\{N - k + 1, \dots, N\}$). Applied pointwise to prefixes $A \cap [1, x]$ of an infinite admissible set, this yields $A(x) \le (2 + o(1))\sqrt{x}$ and $\liminf_{n \to \infty} a_n / n^2 \ge 1/4$.
- **Infinite constructions:** P. Erdős, J.-L. Nicolas, and A. Sárközy (1991) constructed an infinite admissible set with $A(x) \gg x^{5 - 2\sqrt{6}}$; `erdosproblemaday.com/report/875` proved the sharp exponent $3 + 2\sqrt{2}$ for the $C_k$ carry-block construction framework.

We prove an exact finite chain inequality (fully formalized end-to-end from the definition of admissibility in pure Lean 4, zero mathlib, zero hypotheses: `lean/Erdos875.lean`), recover Straus's quadratic bound with zero error term for every $n \ge 1$, and deduce an unconditional constant separation between **infinite** and **finite** admissible sets: $\limsup_{n\to\infty} a_n / n^2 \ge 1/2$ (equivalently $\liminf_{x\to\infty} A(x)/\sqrt{x} \le \sqrt{2} < 2$).

---

## Theorem 1 (Exact Finite Chain Inequality)

**Status:** Unconditional, fully formalized end-to-end in pure Lean 4 (`Erdos875.admissible_chain_sum_bound` and `Erdos875.chainCardSum_closed` in `lean/Erdos875.lean`).

Let $A = \{a_1 < a_2 < \cdots < a_n\} \subset \mathbb{N}_{>0}$ be any admissible set of $n \ge 1$ positive integers. Then for every integer $1 \le k \le n$,
$$\sum_{r=1}^{k} \bigl(r(n - r) + 1\bigr) = \frac{k\bigl(3n(k + 1) - (k + 1)(2k + 1) + 6\bigr)}{6} \le \sum_{i = n - k + 1}^{n} a_i - a_1 + 1. \tag{1}$$

### Proof

For each $r \in \{1, \dots, k\}$, construct an explicit strictly increasing chain $C_r \subseteq S_r(A)$ of cardinality $r(n - r) + 1$ as follows. Start with the smallest $r$-subset $\{a_1, a_2, \dots, a_r\}$. In phase $q = 0$, advance the $r$-th chosen element step-by-step from $a_r$ to $a_n$ ($n - r$ steps). In phase $q = 1$, keep $a_n$ fixed and advance the $(r - 1)$-th chosen element from $a_{r-1}$ to $a_{n-1}$ ($n - r$ steps). Continuing through phase $q = r - 1$ (advancing $a_1$ to $a_{n-r+1}$ while keeping $\{a_{n-r+2}, \dots, a_n\}$ fixed) yields a sequence of $r(n - r) + 1$ distinct $r$-subsets of $A$, ending at $\{a_{n-r+1}, \dots, a_n\}$.

1. Because $a_1 < a_2 < \cdots < a_n$, each single-element increment strictly increases the subset sum, so all $r(n - r) + 1$ sums in $C_r$ are distinct: $|C_r| = r(n - r) + 1$.
2. Since $C_r \subseteq S_r$ and $A$ is admissible, $C_1, \dots, C_k$ are pairwise disjoint.
3. Every element $x \in C_r$ ($1 \le r \le k$) satisfies
   $$a_1 \le x \le \sum_{i = n - r + 1}^{n} a_i \le \sum_{i = n - k + 1}^{n} a_i.$$

Thus $\bigsqcup_{r=1}^{k} C_r \subseteq \bigl\{a_1, a_1 + 1, \dots, \sum_{i = n - k + 1}^{n} a_i\bigr\}$, giving
$$\sum_{r=1}^{k} \bigl(r(n - r) + 1\bigr) \le \sum_{i = n - k + 1}^{n} a_i - a_1 + 1.$$
Evaluating $\sum_{r=1}^{k} (r n - r^2 + 1) = n \frac{k(k+1)}{2} - \frac{k(k+1)(2k+1)}{6} + k$ yields (1). $\square$

---

## Theorem 2 (Exact Cubic Sum Bound & Infinite-vs-Finite Constant Separation)

**Status:** Finite inequality (2) fully formalized in pure Lean 4 (`Erdos875.admissible_total_sum_bound`); asymptotic deduction (3) unconditional elementary-rigorous.

1. Setting $k = n$ in (1) gives, for every admissible set $\{a_1 < \cdots < a_n\} \subset \mathbb{N}_{>0}$ ($n \ge 1$),
   $$\sum_{i=1}^{n} a_i \ge \frac{n^3 + 5n}{6} + a_1 - 1. \tag{2}$$
2. Consequently, every **infinite** admissible set $A = \{a_1 < a_2 < \cdots\} \subset \mathbb{N}_{>0}$ satisfies
   $$\limsup_{n \to \infty} \frac{a_n}{n^2} \ge \frac{1}{2} \qquad \text{and equivalently} \qquad \liminf_{x \to \infty} \frac{A(x)}{\sqrt{x}} \le \sqrt{2} \approx 1.41421 < 2. \tag{3}$$
   In particular, no infinite admissible set can satisfy $a_{n+1} - a_n \le (1 - \varepsilon) n$ for all sufficiently large $n$ (for any $\varepsilon > 0$).

### Proof

**(1)** Plugging $k = n$ into (1) gives $\frac{n(3n(n+1) - (n+1)(2n+1) + 6)}{6} = \frac{n(n^2 + 5)}{6} = \frac{n^3 + 5n}{6} \le \sum_{i=1}^n a_i - a_1 + 1$.

**(2)** Suppose for contradiction that $\limsup_{n \to \infty} a_n / n^2 < 1/2$. Pick $\varepsilon > 0$ and $N_0 \ge 1$ such that $a_i \le (\frac{1}{2} - \varepsilon) i^2$ for all $i \ge N_0$. Summing over $i = 1, \dots, n$ yields
$$\sum_{i=1}^{n} a_i \le \sum_{i=1}^{N_0 - 1} a_i + \left(\frac{1}{2} - \varepsilon\right) \frac{n(n+1)(2n+1)}{6} = \left(\frac{1}{6} - \frac{\varepsilon}{3}\right) n^3 + O(n^2),$$
contradicting (2) for sufficiently large $n$.

For the counting function $A(x)$: if $\liminf_{x \to \infty} A(x)/\sqrt{x} > \sqrt{2}$, pick $\eta > 0$ and $x_0$ so $A(x) \ge (\sqrt{2} + \eta)\sqrt{x}$ for all $x \ge x_0$. Setting $x = a_n$ for large $n$ gives $n = A(a_n) \ge (\sqrt{2} + \eta)\sqrt{a_n}$, so $a_n / n^2 \le (\sqrt{2} + \eta)^{-2} < 1/2$, contradicting $\limsup a_n/n^2 \ge 1/2$.

Finally, if $a_{n+1} - a_n \le c n$ for all $n \ge N_0$, telescoping gives $a_n \le \frac{c}{2} n^2 + O(n)$, so $\limsup a_n / n^2 \le c/2$, forcing $c \ge 1$. $\square$

---

## Theorem 3 (Exact Zero-Error Recovery of Straus's Quadratic Bound)

**Status:** Unconditional, fully formalized end-to-end in pure Lean 4 (`Erdos875.admissible_quadratic_bound` in `lean/Erdos875.lean`).

For every admissible set $\{a_1 < \cdots < a_n\} \subset \mathbb{N}_{>0}$ and every $n \ge 1$,
$$16\, a_n \ge 3 n^2, \qquad \text{hence} \qquad A(x) \le \frac{4}{\sqrt{3}}\sqrt{x} \quad \text{for all } x \ge 1, \tag{4}$$
and in particular $\liminf_{n \to \infty} \frac{\log a_n}{\log n} \ge 2$ and $\limsup_{x \to \infty} \frac{\log A(x)}{\log x} \le \frac{1}{2}$.

### Proof

Apply (1) with $k := \lfloor (3n + 1)/4 \rfloor$ ($1 \le k \le n$) and bound $\sum_{i=n-k+1}^n a_i \le k a_n$, using $a_1 \ge 1$:
$$6 k a_n \ge k\bigl(3n(k + 1) - (k + 1)(2k + 1) + 6\bigr) \implies 6 a_n \ge 3n(k+1) - (k+1)(2k+1) + 6.$$
Writing $n = 4q + r$ ($r \in \{0, 1, 2, 3\}$), we have $k = 3q, 3q+1, 3q+1, 3q+2$ respectively, and exact polynomial expansion gives $8\bigl(3n(k+1) - (k+1)(2k+1) + 6\bigr) - 9n^2 = 24q + c_r > 0$ with $(c_0, c_1, c_2, c_3) = (40, 39, 60, 63)$. Thus $48 a_n \ge 9 n^2$, i.e., $16 a_n \ge 3 n^2$. $\square$

---

## How to Verify

```bash
python verify_875.py
cd ../lean && lake build
```
