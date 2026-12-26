# Erdős #875 — Golden-Ratio Growth Barrier for Admissible Sets

## Problem Statement

Let $A = \{a_1 < a_2 < \cdots\} \subset \mathbb{N}$ be an infinite set of natural numbers, and for each $r \ge 1$ let $S_r$ be the set of all sums of $r$ distinct elements of $A$. Call $A$ **admissible** if the sets $S_r$ ($r \ge 1$) are pairwise disjoint. (Note that any infinite admissible set automatically satisfies $0 \notin A$, since $a = 0 + a \in S_1 \cap S_2$.)

Erdős Problem #875 asks how slowly an infinite admissible set $A$ can grow, and for which $c$ one can keep $a_{n+1} - a_n \le n^c$. The problem remains **open**.

The earlier working report at `erdosproblemaday.com/report/875` proved the sharp exponent $3 + 2\sqrt{2}$ for the $C_k$ carry-block construction framework (and cited Erdős–Nicolas–Sárközy 1991, giving an admissible set with $A(x) \gg x^{5 - 2\sqrt{6}}$). We prove an unconditional **upper** bound on the density of **every** infinite admissible set, involving the golden ratio $\varphi = \frac{1 + \sqrt{5}}{2} \approx 1.618034$.

---

## Theorem 1 (Exact Finite Prefix Inequality)

**Status:** Unconditional elementary-rigorous (core combinatorial inequality formalized in pure Lean 4: `lean/Erdos875.lean`).

Let $A = \{a_1 < a_2 < \cdots\}$ be any admissible set of positive integers (finite or infinite). Then for all integers $1 \le k \le n$ with $n \le |A|$,
$$k n - \frac{k(k - 1)}{2} \le a_n + \sum_{j=1}^{k-1} a_j. \tag{1}$$

### Proof

For each $r \in \{1, \dots, k\}$, define
$$T_r := \bigl\{a_1 + a_2 + \cdots + a_{r-1} + a_j : r \le j \le n\bigr\}.$$
(For $r = 1$, $T_1 = \{a_1, \dots, a_n\}$.)
1. Each element of $T_r$ is the sum of $r$ **distinct** elements of $A$ (since $a_1 < \cdots < a_{r-1} < a_r \le a_j$), so $T_r \subseteq S_r$.
2. Because $A$ is admissible, $S_1, \dots, S_k$ are pairwise disjoint, hence $T_1, \dots, T_k$ are pairwise disjoint.
3. Because $j \mapsto a_1 + \cdots + a_{r-1} + a_j$ is strictly increasing, $|T_r| = n - r + 1$.
4. Every element of $T_r$ is at least $1$ and at most $a_1 + \cdots + a_{r-1} + a_n \le a_1 + \cdots + a_{k-1} + a_n$ (since $r \le k$ and all $a_i \ge 1$).

Thus the disjoint union $\bigsqcup_{r=1}^k T_r$ lies inside $\bigl\{1, 2, \dots, a_n + \sum_{j=1}^{k-1} a_j\bigr\}$, yielding
$$\sum_{r=1}^{k} (n - r + 1) = k n - \frac{k(k - 1)}{2} \le a_n + \sum_{j=1}^{k-1} a_j.$$
$\square$

---

## Corollary 2 (Zero Asymptotic Density)

**Status:** Unconditional elementary-rigorous.

For every infinite admissible set $A = \{a_1 < a_2 < \cdots\}$,
$$\lim_{n \to \infty} \frac{a_n}{n} = \infty \qquad \text{and} \qquad A(x) = o(x) \quad \text{as } x \to \infty.$$

### Proof

Fix any integer $k \ge 1$. Dividing (1) by $n$ and letting $n \to \infty$ gives $\liminf_{n \to \infty} a_n/n \ge k$ (since $k(k-1)/2$ and $\sum_{j=1}^{k-1} a_j$ are independent of $n$). As $k$ is arbitrary, $a_n/n \to \infty$, which is equivalent to $A(x)/x \to 0$. $\square$

---

## Theorem 3 (Golden-Ratio Growth Barrier: $\limsup \frac{\log a_n}{\log n} \ge \varphi$)

**Status:** Unconditional elementary-rigorous.

Let $\varphi := \frac{1 + \sqrt{5}}{2} \approx 1.618034$. For every infinite admissible set $A = \{a_1 < a_2 < \cdots\}$,
$$\limsup_{n \to \infty} \frac{\log a_n}{\log n} \ge \varphi \qquad \text{and equivalently} \qquad \liminf_{x \to \infty} \frac{\log A(x)}{\log x} \le \frac{1}{\varphi} = \frac{\sqrt{5} - 1}{2} \approx 0.618034. \tag{2}$$

### Proof

Suppose for contradiction that $\limsup_{n \to \infty} (\log a_n)/(\log n) < \varphi$. Choose $\alpha$ with $1 < \alpha < \varphi$ (valid since $\alpha$ can always be increased to lie in $(1, \varphi)$) and a constant $C \ge 1$ such that
$$a_m \le C m^\alpha \qquad \text{for all } m \ge 1.$$
By monotonicity of $t \mapsto t^\alpha$, for every integer $k \ge 1$,
$$\sum_{j=1}^{k-1} a_j \le C \sum_{j=1}^{k-1} j^\alpha \le C \int_{0}^{k} t^\alpha\,dt = \frac{C}{\alpha + 1} k^{\alpha + 1}.$$
Substituting this and $a_n \le C n^\alpha$ into (1) gives, for all $1 \le k \le n$,
$$k n - \frac{k^2}{2} \le C n^\alpha + \frac{C}{\alpha + 1} k^{\alpha + 1}. \tag{3}$$

Now set $k := \lfloor (n / C)^{1/\alpha} \rfloor$. Since $\alpha > 1$, for all sufficiently large $n$ we have:
1. $1 \le k \le n/2$, hence $k^2/2 \le k n / 4$;
2. $k \ge \frac{1}{2} (n / C)^{1/\alpha}$;
3. $k^\alpha \le n/C$, hence $\frac{C}{\alpha + 1} k^{\alpha + 1} \le \frac{k n}{\alpha + 1} < \frac{k n}{2}$ (since $\alpha > 1 \implies \alpha + 1 > 2$).

Plugging items 1–3 into (3) gives
$$\frac{k n}{4} = k n - \frac{k n}{4} - \frac{k n}{2} \le C n^\alpha,$$
and therefore
$$\frac{1}{8 C^{1/\alpha}}\, n^{1 + 1/\alpha} \le C n^\alpha \implies n^{1 + 1/\alpha - \alpha} \le 8 C^{1 + 1/\alpha}.$$
Since $1 < \alpha < \varphi = \frac{1+\sqrt{5}}{2}$, we have $\alpha^2 - \alpha - 1 < 0$, so $1 + 1/\alpha - \alpha > 0$. Letting $n \to \infty$ yields a contradiction.

The equivalent statement for $A(x)$ follows immediately: if $A(x) \ge c x^{1/\alpha}$ for all large $x$ with $1 < \alpha < \varphi$, setting $x = a_n$ gives $n \ge c a_n^{1/\alpha}$, i.e., $a_n \le c^{-\alpha} n^\alpha$, contradicting the first inequality. $\square$

---

## Remark

Theorem 3 shows that no infinite admissible set can have counting function $A(x) \gg x^{0.618035}$ (equivalently $a_n \ll n^{1.618033}$). It complements the lower-bound side $A(x) \gg x^{5 - 2\sqrt{6}}$ (Erdős–Nicolas–Sárközy 1991) and the carry-block barrier $3 + 2\sqrt{2}$ in `report/875`. Note that for consecutive gaps $a_{n+1} - a_n \le n^c$, summing yields $a_n \ll n^{c+1}$, which forces $c \ge \varphi - 1 \approx 0.618$ (weaker than the gap bound $c \ge 1$ noted in `erdosproblemaday.com/report/875`, while Theorem 3 directly bounds the growth exponent of $a_n$ and $A(x)$).

## How to Verify

```bash
python verify_875.py
cd ../lean && lake build
```
