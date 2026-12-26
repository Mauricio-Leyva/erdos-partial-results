# Erdős #774 — Quantitative Greedy Bound and Exponential Scale Lower Bound for Proportionately Dissociated Sets

## Problem Statement

A subset $D \subset \mathbb{N}$ is **dissociated** if all finite subset sums of $D$ are distinct (equivalently, $D$ admits no nonzero relation with coefficients in $\{-1, 0, 1\}$). A set $A \subset \mathbb{N}$ is **proportionately dissociated** if there exists a global constant $\delta > 0$ such that every finite subset $B \subseteq A$ contains a dissociated subset of size at least $\delta |B|$.

Erdős Problem #774 asks whether every infinite proportionately dissociated set is a finite union of dissociated sets. The problem remains **open**.

Using the notation of `erdosproblemaday.com/report/774`, for any finite nonempty $F \subset \mathbb{N}$ define
$$\alpha(F) := \max\{|D| : D \subseteq F \text{ dissociated}\}, \qquad \rho(F) := \min_{\varnothing \ne B \subseteq F} \frac{\alpha(B)}{|B|}, \qquad \chi_d(F) := \min\{r : F \text{ is a union of } r \text{ dissociated sets}\}.$$
That report proved (modulo de Bruijn–Erdős compactness) that #774 is equivalent to $C(\delta) := \sup\{\chi_d(F) : \rho(F) \ge \delta\} < \infty$ for every $\delta > 0$, and verified an exact table up to $15$ points.

We prove two unconditional quantitative bounds on any finite set $F$ with $\rho(F) \ge \delta$ (with the core arithmetic lemmas formalized in pure Lean 4: `lean/Erdos774.lean`).

---

## Theorem 1 (Greedy Upper Bound on $\chi_d(F)$ and Minimum Counterexample Size)

**Status:** Unconditional elementary-rigorous.

Let $F \subset \mathbb{N}$ be a finite nonempty set with $\rho(F) \ge \delta \in (0, 1)$. Then
$$\chi_d(F) \le \left\lceil \frac{\ln |F|}{\ln\bigl(1 / (1 - \delta)\bigr)} \right\rceil + 1 \le \frac{\ln |F|}{\delta} + 2. \tag{1}$$
Equivalently, any finite set $F$ with $\rho(F) \ge \delta$ and $\chi_d(F) \ge t$ ($t \ge 1$) must satisfy
$$|F| \ge (1 - \delta)^{-(t - 1)} \ge e^{\delta(t - 1)}. \tag{2}$$

*(For the finite obstruction program of `report/774`, forcing $\chi_d(F) \ge t$ at fixed $\delta$ requires $|F|$ to grow at least exponentially in $t$.)*

### Proof

Construct dissociated sets $D_1, D_2, \dots$ greedily: set $F_0 := F$, and while $F_i \ne \varnothing$, pick a dissociated subset $D_{i+1} \subseteq F_i$ of size $|D_{i+1}| = \alpha(F_i) \ge \delta |F_i|$, and set $F_{i+1} := F_i \setminus D_{i+1}$. Then
$$|F_{i+1}| = |F_i| - |D_{i+1}| \le (1 - \delta) |F_i|.$$
By induction, $|F_r| \le (1 - \delta)^r |F|$ for every $r \ge 0$. Set $r := \lceil \ln|F| / \ln(1/(1-\delta)) \rceil$. Then $(1 - \delta)^r |F| \le 1$, so $|F_r| \le 1$. Since $\rho(F) > 0$ implies $0 \notin F$, any subset of size $\le 1$ is dissociated, so $F_r$ uses at most $1$ more color, proving the first inequality of (1).

For the second inequality of (1), since $1 - \delta \le e^{-\delta}$ for all $\delta \in (0, 1)$, we have $\ln(1/(1-\delta)) \ge \delta$, so $\lceil \ln|F|/\ln(1/(1-\delta)) \rceil + 1 \le \ln|F|/\delta + 2$. For (2), if $|F| < (1-\delta)^{-(t-1)}$, then $|F_{t-1}| \le (1-\delta)^{t-1}|F| < 1$, forcing $|F_{t-1}| = 0$ (as $|F_{t-1}| \in \mathbb{N}$) and hence $\chi_d(F) \le t - 1 < t$, a contradiction. $\square$

---

## Theorem 2 (Exponential Scale Lower Bound on $\max F$)

**Status:** Unconditional elementary-rigorous.

Let $D \subset \mathbb{N}_{>0}$ be any finite dissociated set of size $d := |D|$ with $M := \max D$. Then
$$2^d - 1 \le d \cdot M. \tag{3}$$
Consequently, for any finite nonempty $F \subset \mathbb{N}_{>0}$ with $\rho(F) \ge \delta > 0$,
$$\alpha(F) \le \log_2\bigl(1 + |F| \cdot \max F\bigr) \qquad \text{and} \qquad \max F \ge \frac{2^{\delta |F|} - 1}{|F|}. \tag{4}$$

### Proof

The map $X \mapsto \sum_{x \in X} x$ from the $2^d - 1$ nonempty subsets of $D$ into $\{1, 2, \dots, d \cdot M\}$ is injective because $D$ is dissociated. Hence $2^d - 1 \le d \cdot M$. Applying this to a maximum dissociated subset $D \subseteq F$ (where $d = \alpha(F) \le |F|$ and $\max D \le \max F$) gives $2^{\alpha(F)} - 1 \le |F| \cdot \max F$. Using $\alpha(F) \ge \delta |F|$ yields (4). $\square$

---

## Note on $0 \notin F$

If $0 \in F$, then $B = \{0\}$ has no nonempty dissociated subset (since $\sum_{x \in \varnothing} x = 0 = \sum_{x \in \{0\}} x$), so $\alpha(\{0\}) = 0$ and $\rho(F) = 0$. Hence $\rho(F) > 0$ automatically implies $0 \notin F$ and $F \subset \mathbb{N}_{>0}$.

## How to Verify

```bash
python verify_774.py
cd ../lean && lake build
```
