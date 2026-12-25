# Erdős #812 — Double-Transfer Lemma, Supermultiplicativity, and Tightened Ratio Waiting Intervals

## Problem Statement

Let $r(s, t)$ denote the two-color Ramsey number, $R(n) := r(n, n)$, $\Delta_n := R(n+1) - R(n)$, and $q_n := R(n+1)/R(n)$. Erdős Problem #812 asks whether
1. $q_n = R(n+1)/R(n) \ge 1 + c$ for some absolute constant $c > 0$ and all sufficiently large $n$; and
2. $\Delta_n = R(n+1) - R(n) \gg n^2$ (or even $\Delta_n / n^2 \to \infty$).

Both questions remain **open**. The working report at `erdosproblemaday.com/report/812` proved:
- the transfer lemma $R(n+h) - R(n) \ge r(h+1, n+h) - 1$ (from BEFS Theorem 2),
- the linear bound $\Delta_n \ge 4n - 4$ (from BEFS Theorem 1),
- the `h = 2` HHKP consequence $\Delta_n + \Delta_{n+1} \ge (\frac{1}{2} + o(1)) n^2 / \log n$,
- `p`-syndetic superpolynomial gaps from Mattheus–Verstraëte (`h = 3`) and Bradač (`h = p`), and
- the elementary ratio results $\limsup q_n \ge \sqrt{2}$ and “every $[x, 6x)$ contains a $j$ with $q_j \ge 1.1$.”

We prove three self-contained partial improvements.

---

## Theorem 1 (Exact Double-Transfer Lemma — Factor-of-2 Improvement for All $h \ge 1$)

**Status:** Unconditional elementary-rigorous.

For all integers $n \ge 2$ and $h \ge 1$,
$$R(n + h) - R(n) \ge r(h + 1, n) + r(h + 1, n + h) - 2. \tag{1}$$

### Proof

Recall the blue-join inequality: for any $m \ge 2$ and $1 \le h \le t - 2$, joining an $(m, t-h)$-good coloring and an $(m, h+1)$-good coloring with all cross-edges blue yields an $(m, t)$-good coloring (no red $K_m$ crosses between the parts, and any blue clique meets the parts in at most $t - h - 1$ and $h$ vertices, hence at most $t - 1$). Thus
$$r(m, t) \ge r(m, t - h) + r(m, h + 1) - 1. \tag{2}$$

Now apply (2) **twice** instead of discarding $r(n+h, n) - R(n)$:
1. Set $(m, t) = (n, n + h)$ (valid since $n \ge 2 \implies h \le n + h - 2$). By symmetry,
   $$r(n + h, n) = r(n, n + h) \ge r(n, n) + r(n, h + 1) - 1 = R(n) + r(h + 1, n) - 1.$$
2. Set $(m, t) = (n + h, n + h)$ (valid since $h \le n + h - 2$). Using step 1 and symmetry:
   $$R(n + h) \ge r(n + h, n) + r(n + h, h + 1) - 1 \ge R(n) + r(h + 1, n) + r(h + 1, n + h) - 2.$$

Rearranging gives (1). $\square$

### Consequence (Exact Factor-of-2 Doubling of `report/812` Equations (3)–(5))

For any fixed $h \ge 1$, since $r(h+1, n) \sim r(h+1, n+h)$ in any lower bound of the form $r(h+1, k) \ge c_h k^h / (\log k)^{\beta_h}$, (1) **doubles** the leading constant compared to `report/812`'s transfer lemma $R(n+h) - R(n) \ge r(h+1, n+h) - 1$:
- For $h = 2$: if $r(3, k) \ge (\alpha + o(1)) k^2 / \log k$, then (1) gives
  $$\Delta_n + \Delta_{n+1} \ge (2\alpha + o(1)) \frac{n^2}{\log n}.$$
  *(Using the HHKP bound $\alpha = 1/2$ cited in `report/812`, this improves `report/812`'s $(1/2 + o(1)) n^2 / \log n$ to $(1 + o(1)) n^2 / \log n$.)*
- For $h = 3$ (Mattheus–Verstraëte) and every fixed $h = p \ge 2$ (Bradač), the leading constant in the $p$-step sum $\sum_{i=0}^{p-1} \Delta_{n+i}$ is likewise doubled.

`verify_812.py` explicitly constructs and brute-force checks the combined double-transfer witness graphs $A' \cup C$ for $(n, h) = (2, 1)$ ($4$ vertices, $(3,3)$-free), $(3, 1)$ ($10$ vertices, $(4,4)$-free), and $(3, 2)$ ($23$ vertices, $(5,5)$-free).

---

## Lemma 2 (Lexicographic Blow-up / Supermultiplicativity of $f(m) := R(m+1) - 1$)

**Status:** Unconditional elementary-rigorous (classical product construction, self-contained verification).

For all integers $a, b \ge 1$ and $n \ge 2$,
$$r\bigl(a(n-1)+1,\ b(n-1)+1\bigr) - 1 \ge \bigl(r(a+1, b+1) - 1\bigr)\bigl(R(n) - 1\bigr).$$
In particular, setting $a = b$ and writing $c := n - 1$ and $f(m) := R(m+1) - 1$, we have the supermultiplicative inequality
$$f(ac) \ge f(a) f(c) \qquad (a, c \ge 1). \tag{3}$$

### Proof

Take an $(a+1, b+1)$-good coloring $F$ on $r(a+1, b+1)-1$ vertices and an $(n, n)$-good coloring $H$ on $R(n)-1$ vertices. Replace each vertex of $F$ by a copy of $H$, coloring edges inside each copy as in $H$ and edges between distinct copies according to the color of the corresponding edge in $F$. Any red clique projects onto a red clique in $F$ (meeting at most $a$ copies) and intersects each copy in at most $n-1$ vertices, so has size at most $a(n-1)$; symmetrically, every blue clique has size at most $b(n-1)$. $\square$

`verify_812.py` explicitly constructs and brute-force verifies the blow-up $C_5[C_5]$ on $25$ vertices as strictly $(5, 5)$-free.

---

## Theorem 3 (Tightened Multiplicative Waiting-Interval Bounds for $q_n$)

**Status:** Unconditional elementary-rigorous.

Using only the classical bounds $R(k) \le \binom{2k-2}{k-1} \le 4^{k-1}$ ($k \ge 1$) and $R(k) > \lfloor 2^{k/2} \rfloor$ — hence $R(k) > 2^{k/2}$ as an integer — for all $k \ge 4$: for every integer $L \ge 5$ and every integer $x \ge 2$,
$$\prod_{j=x}^{Lx - 1} q_j = \frac{R(Lx)}{R(x)} > \frac{2^{Lx/2}}{4^{x-1}} = 4 \cdot 2^{(L/2 - 2) x}.$$
Since the product contains $(L - 1) x$ factors, there exists $j \in [x, Lx)$ with
$$q_j > 2^{\frac{L - 4}{2(L - 1)}}.$$

Specific exact consequences verified in `verify_812.py`:
- Every $[x, 5x)$ ($x \ge 2$) contains a $j$ with $q_j > 1.09$ (since $1.09^8 < 2$).
- Every $[x, 6x)$ ($x \ge 2$) contains a $j$ with $q_j > 1.148$ (since $1.148^5 < 2$, improving `report/812`'s $1.1$ on the exact same interval).
- Every $[x, 7x)$ ($x \ge 2$) contains a $j$ with $q_j > 1.189$ (since $1.189^4 < 2$).

*(Note: this remains a multiplicative waiting interval $[x, Lx)$, not an additive one; both questions in Erdős #812 remain open.)*

---

## How to Verify

```bash
python verify_812.py
```

Pure Python 3 (`stdlib` only), runs in under 0.1 seconds.
