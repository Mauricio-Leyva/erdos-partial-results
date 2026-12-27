# Erdős Partial Results

A consolidated repository of verified partial results, self-contained expositions, and machine-checked Lean 4 proofs on open Erdős problems. Each directory includes a write-up (`PROOF.md`), summary (`README.md`), and standalone pure-Python (`stdlib`-only) verifier (`verify_<n>.py`).

## Partial Results

| Problem | Status | Folder | Summary | Verification |
|---:|---|---|---|---|
| **#893** | [`VERIFIED`](https://erdosproblemaday.com/submission/b4pd7y) | [`erdos-893-mersenne-ratios/`](erdos-893-mersenne-ratios/) | $f(2n)/f(n) > 4$ for $33 \le n \le 2^{20}-1$ (and $\ge 3$ for $1 \le n \le 2^{20}-1$), exact 8-fold obstruction, and exponential bound on $A(2^a r)$ | `verify_893.py` · [`lean/Erdos893.lean`](lean/Erdos893.lean) |
| **#812** | [`VERIFIED`](https://erdosproblemaday.com/submission/7tjyfu) | [`erdos-812-ramsey-gaps/`](erdos-812-ramsey-gaps/) | Factor-of-2 double-transfer lemma $R(n+h)-R(n) \ge r(h+1,n)+r(h+1,n+h)-2$, supermultiplicativity, and tightened ratio waiting intervals | `verify_812.py` · [`lean/Erdos812.lean`](lean/Erdos812.lean) |
| **#1053** | [`VERIFIED`](https://erdosproblemaday.com/submission/xagb4s) | [`erdos-1053-multiperfect/`](erdos-1053-multiperfect/) | Explicit-Mertens bound $P^+(n) > \exp((K+\sqrt{K^2-2})/2)$ ($k \ge 9$; $q/(q-1)$ boost for $k \ge 11$ or $P^+(n) \ge 286$), exact $\omega_{\min}/P_{\min}$ tables ($k \le 12$, OEIS A005579), and odd $2$-adic structure | `verify_1053.py` · [`lean/Erdos1053.lean`](lean/Erdos1053.lean) |
| **#875** | [`VERIFIED`](https://erdosproblemaday.com/submission/mhkgxe) | [`erdos-875-admissible-sums/`](erdos-875-admissible-sums/) | Exact chain inequality ($\|C_r\| = r(n-r)+1$), cubic sum bound $\sum_{i=1}^n a_i \ge \frac{n^3+5n}{6}+a_1-1$, $\limsup a_n/n^2 \ge 1/2$ ($\liminf A(x)/\sqrt{x} \le \sqrt{2} < 2$), and zero-error $16 a_n \ge 3n^2$ | `verify_875.py` · [`lean/Erdos875.lean`](lean/Erdos875.lean) |
| **#1156** | [`VERIFIED`](https://erdosproblemaday.com/submission/68zv85) | [`erdos-1156-chromatic-concentration/`](erdos-1156-chromatic-concentration/) | Exact all-$n$ closed form for $a_{n,n-2}$, all-$n$ factor-4 upper-tail log-concavity, and $M$-modal sliding-interval theorem | `verify_1156.py` · [`lean/Erdos1156.lean`](lean/Erdos1156.lean) |
| **#345** | [`VERIFIED`](https://erdosproblemaday.com/submission/mmk6i4) | [`erdos-345-power-completeness/`](erdos-345-power-completeness/) | Counting bound, $\{0,1\}$-modulus obstruction $(2, 4k)$ for $k=2^t$, and anti-mean bound with $\exp(\Omega(k/(\log k)^2))$ inflation | `verify_345.py` · [`lean/Erdos345.lean`](lean/Erdos345.lean) |
| **#1156** | Ready | [`erdos-1156-chromatic-concentration/`](erdos-1156-chromatic-concentration/) | Exact all-$n$ closed form for $a_{n,n-2}$ ($a_{8,6}=201{,}824$), unconditional all-$n$ factor-of-4 upper-tail log-concavity $a_{n,n-1}^2 > 4 a_{n,n-2} a_{n,n}$, and general $M$-modal sliding-interval theorem | `verify_1156.py` · [`lean/Erdos1156.lean`](lean/Erdos1156.lean) |
| **#345** | Ready | [`erdos-345-power-completeness/`](erdos-345-power-completeness/) | Universal counting bound, exact prime-power $\{0,1\}$-modulus minimum-sum obstructions ($q=4k$ for $k=2^t$), and anti-mean modular counting bound with $\exp(\Omega(k/(\log k)^2))$ inflation over plain counting | `verify_345.py` · [`lean/Erdos345.lean`](lean/Erdos345.lean) |

## Extensions of known results

| Problem | Folder | Result | Verification |
|---:|---|---|---|
| **#348** | [`erdos-348-prefix-sums/`](erdos-348-prefix-sums/) | Exact criterion for central prefix intervals in complete sequences, extending [Geneson's Theorem 2](https://arxiv.org/abs/2609.25107). Sharp margin $2T-1$ for $T\ge2$ and a sparse-pair extension of Proposition 5. [Review of the original submission · PARTIAL](https://erdosproblemaday.com/submission/zj490p) | [Criterion](lean/Erdos348.lean) · [Sparse pairs in Lean](lean/Erdos348Sparse.lean) · [Python checks](erdos-348-prefix-sums/verify_348.py) of the examples |

## Expositions & Background Notes

Self-contained proofs and exact checks compiled alongside classical literature results (not claimed as new bounds):

| Problem | Folder | Scope & Prior Literature | Verification |
|---:|---|---|---|
| **#969** | [`erdos-969-squarefree-error/`](erdos-969-squarefree-error/) | Elementary explicit bound $\|E(x)\| < \frac{32}{25}\sqrt{x} + \frac{3518}{225}$ ($x \ge 36$) via finite-sieve Abel summation; stronger bounds exist in Moser–MacLeod (1966) and Cohen–Dress–El Marraki | `verify_969.py` |
| **#313** | [`erdos-313-primary-pseudoperfect/`](erdos-313-primary-pseudoperfect/) | Squarefree characterization, $\|P\| \le 4$ classification, $\gcd(m,6)=1 \implies \|P\| \ge 27$, and kernel-verified A054377 terms; cf. Butske–Jaje–Mayernik (2000), Han Wang (`arXiv:2605.21518`), Mavrotheris (2026) | `verify_313.py` · [`lean/Erdos313.lean`](lean/Erdos313.lean) |
| **#774** | [`erdos-774-proportionately-dissociated/`](erdos-774-proportionately-dissociated/) | Sharp greedy bound $\chi_d(F) \le \lfloor \ln\|F\|/\ln(1/(1-\delta))\rfloor + 1$ and discrete-variance bound $4^d-1 \le 3\sum a^2$; cf. Erdős–Moser (1956), Dubroff–Fox–Xu (2021) | `verify_774.py` · [`lean/Erdos774.lean`](lean/Erdos774.lean) |
| **#830** | [`erdos-830-amicable-pairs/`](erdos-830-amicable-pairs/) | Euler–Thābit modular obstructions, opposite-parity structure, and abundancy-product bounds | `verify_830.py` |
| **#724** | [`erdos-724-mols/`](erdos-724-mols/) | Cyclic Sylow-$2$ DM obstruction (Hall–Paige/Jungnickel), explicit $(12,3,1)$-DM & $2$ MOLS($12$), MacNeish $\sqrt{n}$ threshold, and Bruck–Ryser / Shrikhande upper bounds | `verify_724.py` |

## Lean 4 Formalizations (`lean/`)

Zero-dependency Lean 4 (`v4.37.1`, no mathlib, no `sorry`, no `native_decide`) proofs verified with `lake build`:

- [`lean/Erdos348.lean`](lean/Erdos348.lean) proves `central_iff_avoids` and `fixed_margin` for every complete nondecreasing sequence of positive integers. The [sharpness construction](erdos-348-prefix-sums/PROOF.md#4-optimal-uniform-margin) is proved on paper.
- [`lean/Erdos348Sparse.lean`](lean/Erdos348Sparse.lean) proves the [sparse-pair theorem](erdos-348-prefix-sums/PROOF.md#6-sparse-pairs-and-simultaneous-finite-deletions), including a common tail for all successful finite deletions.

- [`lean/Erdos893.lean`](lean/Erdos893.lean) — checks the arithmetic ingredients of Theorem 1 (it does not prove Theorem 1 itself): `fermat_not_square`, kernel-verified proper divisors for $F_5 \dots F_{19}$ (plus $F_{21}, F_{23}$), `deficit_eq_64`, `surplus_pos`, and `b9_factor`.
- [`lean/Erdos812.lean`](lean/Erdos812.lean) — proves `double_transfer` taking symmetry, positivity, and the blue-join inequality as hypotheses (for all $n \ge 2, h \ge 1$), plus the numerical integer inequalities `wait_L5`–`wait_L8` supporting Theorem 3 (not formal proofs of the waiting-interval bounds themselves).
- [`lean/Erdos1053.lean`](lean/Erdos1053.lean) — proves `geomSum_odd_factor`, `evenGeomSum_mod4`, exact parity/mod-4 lemmas, and `odd_transfer_gt`.
- [`lean/Erdos875.lean`](lean/Erdos875.lean) — end-to-end proofs from `Admissible` of `admissible_chain_sum_bound`, `admissible_total_sum_bound`, and `admissible_quadratic_bound` (including pigeonhole `nodup_le_range`).
- [`lean/Erdos1156.lean`](lean/Erdos1156.lean) — proves `a_n_n2_piece_sum_eq` (algebraic cancellation), exact values $n = 4\dots 10$, `upper_tail_log_concave_factor4` (all $n \ge 4$), `unimodal_sliding_interval`, and `m_modal_sliding_interval` end-to-end.
- [`lean/Erdos345.lean`](lean/Erdos345.lean) — end-to-end proofs from `IsThreshold` of `counting_lower_bound`, `isZeroOneMod_pow2`, `zero_one_mod_not_sum`, `zero_one_mod_min_sum_bound`, `powerSubsetSums_mod_count`, `anti_mean_modular_counting_bound`, and `k4_threshold_lb`.
- [`lean/Erdos313.lean`](lean/Erdos313.lean) — sound $6k \pm 1$ primality checker (`isPrime_sound`), full verification of the first 6 terms of A054377, `|P| = 4` algebra, `odd_k1_lt_one`..`odd_k8_lt_one`, and `coprime6_k26_lt_one`.
- [`lean/Erdos774.lean`](lean/Erdos774.lean) — end-to-end proofs from `IsDissociated` of `dissociated_sum_bound`, `dissociated_max_bound`, `dissociated_sumSq_bound`, and `dissociated_max_sq_bound`, plus `greedy_zero_of_lt`.

```bash
cd lean && lake build
```

## Earlier Standalone Repositories

- **#677** (`VERIFIED`): https://github.com/Mauricio-Leyva/erdos-677-linear-wedge
- **#891** (`PARTIAL`): https://github.com/Mauricio-Leyva/erdos-891-smooth-centres
- **#1082** (`PARTIAL`): https://github.com/Mauricio-Leyva/erdos-1082-distinct-distances
