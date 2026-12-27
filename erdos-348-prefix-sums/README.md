# Erdős #348 — An exact criterion for central prefix intervals

**Status.** Lean 4 checks the equivalence and the sufficient margin below. The sharpness construction has a written proof and finite Python checks. This note was prepared with OpenAI Codex and awaits independent review.

[Geneson, Theorem 1](https://arxiv.org/abs/2609.25107) already answers [the deletion question](https://erdosproblemaday.com/problem/348). A sequence can survive every deletion of $m$ terms and fail after every deletion of $n$ terms, $0\le m<n$, exactly when $m\le 1$. Here we study the central interval theorem used in that proof. We do not claim priority for the refinement.

## Result

Let a nondecreasing sequence of positive integers represent every integer from $T$ on by finite sums of distinct indexed occurrences. Write $P_j$ for the subset sums of its first $j$ terms, $S_j$ for their total, and $H$ for the finite set of nonnegative integers missing from the entire sequence.

Then

$$
[T,S_N-T]\subseteq P_N\ \text{for all sufficiently large }N
\quad\Longleftrightarrow\quad
S_j-a_{j+1}\notin H+H\ \text{for all sufficiently large }j.
$$

The same hole may be used twice. If $S_j-a_{j+1}=e+f$ with $e,f\in H$, the next prefix misses $S_j-e=a_{j+1}+f$. The reverse implication shows that only finitely many such coincidences suffice for eventual central coverage.

Geneson's Theorem 2 assumes $S_j-a_{j+1}\to\infty$. Already $S_j-a_{j+1}\ge2T-1$ eventually suffices. For every $T\ge2$ we give a complete sequence showing that replacing $2T-1$ by $2T-2$ fails.

## Verification

- [PROOF.md](PROOF.md) gives the criterion, its sharp uniform margin, both example families and an exposition of the known classification.
- [Erdos348.lean](../lean/Erdos348.lean) proves `Erdos348.central_iff_avoids` and `Erdos348.fixed_margin` from the definitions. It uses zero-based indexing, so `a j` is the term after a prefix of length `j`. The file prints the axioms used by both theorems.
- [verify_348.py](verify_348.py) checks finite subset-sum identities by integer bitsets, including three blocks for each $2\le T\le64$. The infinite claims are justified in the proof.

From the repository root, run

~~~sh
python erdos-348-prefix-sums/verify_348.py
cd lean
lake build Erdos348
~~~

The Lean target uses the repository's pinned toolchain and no external libraries. Both theorem checks report only `propext`, `Classical.choice` and `Quot.sound`. The Lean file does not formalize the example families or Geneson's deletion classification.
