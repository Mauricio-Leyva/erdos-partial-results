# Erdős Partial Results

A consolidated repository of verified partial results, self-contained expositions, and machine-checked Lean 4 proofs on open Erdős problems. Each directory includes a write-up (`PROOF.md`), summary (`README.md`), and standalone pure-Python (`stdlib`-only) verifier (`verify_<n>.py`).

## Partial Results

| Problem | Status | Folder | Summary | Verification |
|---:|---|---|---|---|
| **#893** | [`VERIFIED`](https://erdosproblemaday.com/submission/b4pd7y) | [`erdos-893-mersenne-ratios/`](erdos-893-mersenne-ratios/) | $f(2n)/f(n) > 4$ for $33 \le n \le 2^{20}-1$ (and $\ge 3$ for $1 \le n \le 2^{20}-1$), exact 8-fold obstruction, and exponential bound on $A(2^a r)$ | `verify_893.py` · [`lean/Erdos893.lean`](lean/Erdos893.lean) |
| **#812** | [`VERIFIED`](https://erdosproblemaday.com/submission/7tjyfu) | [`erdos-812-ramsey-gaps/`](erdos-812-ramsey-gaps/) | Factor-of-2 double-transfer lemma $R(n+h)-R(n) \ge r(h+1,n)+r(h+1,n+h)-2$, supermultiplicativity, and tightened ratio waiting intervals | `verify_812.py` · [`lean/Erdos812.lean`](lean/Erdos812.lean) |
| **#1053** | [`VERIFIED`](https://erdosproblemaday.com/submission/xagb4s) | [`erdos-1053-multiperfect/`](erdos-1053-multiperfect/) | Explicit-Mertens bound $P^+(n) > \exp((K+\sqrt{K^2-2})/2)$ ($k \ge 9$; $q/(q-1)$ boost for $k \ge 11$ or $P^+(n) \ge 286$), exact $\omega_{\min}/P_{\min}$ tables ($k \le 12$, OEIS A005579), and odd $2$-adic structure | `verify_1053.py` · [`lean/Erdos1053.lean`](lean/Erdos1053.lean) |

## Expositions & Background Notes

Self-contained proofs and exact checks compiled alongside classical literature results (not claimed as new bounds):

| Problem | Folder | Scope & Prior Literature | Verification |
|---:|---|---|---|
| **#969** | [`erdos-969-squarefree-error/`](erdos-969-squarefree-error/) | Elementary explicit bound $\|E(x)\| < \frac{32}{25}\sqrt{x} + \frac{3518}{225}$ ($x \ge 36$) via finite-sieve Abel summation; stronger bounds exist in Moser–MacLeod (1966) and Cohen–Dress–El Marraki | `verify_969.py` |
| **#830** | [`erdos-830-amicable-pairs/`](erdos-830-amicable-pairs/) | Euler–Thābit modular obstructions, opposite-parity structure, and abundancy-product bounds | `verify_830.py` |
| **#724** | [`erdos-724-mols/`](erdos-724-mols/) | Cyclic Sylow-$2$ DM obstruction (Hall–Paige/Jungnickel), explicit $(12,3,1)$-DM & $2$ MOLS($12$), MacNeish $\sqrt{n}$ threshold, and Bruck–Ryser / Shrikhande upper bounds | `verify_724.py` |

## Lean 4 Formalizations (`lean/`)

Zero-dependency Lean 4 (`v4.37.1`, no mathlib, no `sorry`, no `native_decide`) proofs verified with `lake build` (`13 jobs`, ~1 s):

- [`lean/Erdos893.lean`](lean/Erdos893.lean) — checks the arithmetic ingredients of Theorem 1 (it does not prove Theorem 1 itself): `fermat_not_square`, kernel-verified proper divisors for $F_5 \dots F_{19}$ (plus $F_{21}, F_{23}$), `deficit_eq_64`, `surplus_pos`, and `b9_factor`.
- [`lean/Erdos812.lean`](lean/Erdos812.lean) — proves `double_transfer` taking symmetry, positivity, and the blue-join inequality as hypotheses (for all $n \ge 2, h \ge 1$), plus the numerical integer inequalities `wait_L5`–`wait_L8` supporting Theorem 3 (not formal proofs of the waiting-interval bounds themselves).
- [`lean/Erdos1053.lean`](lean/Erdos1053.lean) — proves `geomSum_odd_factor`, `evenGeomSum_mod4`, exact parity/mod-4 lemmas, and `odd_transfer_gt`.

```bash
cd lean && lake build
```

## Earlier Standalone Repositories

- **#677** (`VERIFIED`): https://github.com/Mauricio-Leyva/erdos-677-linear-wedge
- **#891** (`PARTIAL`): https://github.com/Mauricio-Leyva/erdos-891-smooth-centres
- **#1082** (`PARTIAL`): https://github.com/Mauricio-Leyva/erdos-1082-distinct-distances
