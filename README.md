# Erdős Partial Results

Consolidated repository of audited, self-contained partial results on open Erdős problems. Each subfolder contains a complete write-up (`PROOF.md`), summary (`README.md`), submission draft (`SUBMISSION_<n>.md`), and standalone pure-Python (`stdlib`-only) verifier (`verify_<n>.py`).

## Index

| Problem | Folder | Key Partial Result | Verifier |
|---:|---|---|---|
| **#893** | [`erdos-893-mersenne-ratios/`](erdos-893-mersenne-ratios/) | $f(2n)/f(n) > 4$ for $33 \le n \le 2^{20}-1$ (and $\ge 3$ for $1 \le n \le 2^{20}-1$), 8-fold obstruction, and exponential bound on $A(2^a r)$ | `python erdos-893-mersenne-ratios/verify_893.py` (`0.05 s`) |
| **#1053** | [`erdos-1053-multiperfect/`](erdos-1053-multiperfect/) | Exponential bound $P^+(n) > \exp((K+\sqrt{K^2-2})/2)$ ($k \ge 9$; $q/(q-1)$ boost for $k \ge 11$ or $P^+(n) \ge 286$), exact $\omega_{\min}/P_{\min}$ tables ($k \le 12$), and odd $2$-adic structure | `python erdos-1053-multiperfect/verify_1053.py` (`0.002 s`) |
| **#812** | [`erdos-812-ramsey-gaps/`](erdos-812-ramsey-gaps/) | Factor-of-2 double-transfer lemma $R(n+h)-R(n) \ge r(h+1,n)+r(h+1,n+h)-2$, supermultiplicativity, and tightened ratio waiting intervals | `python erdos-812-ramsey-gaps/verify_812.py` (`0.001 s`) |
| **#830** | [`erdos-830-amicable-pairs/`](erdos-830-amicable-pairs/) | Euler mod-$3$ parity and Thābit mod-$5/7/11/13$ obstructions, opposite-parity structure, and abundancy-product bounds | `python erdos-830-amicable-pairs/verify_830.py` (`0.008 s`) |
| **#724** | [`erdos-724-mols/`](erdos-724-mols/) | Nontrivial cyclic Sylow-$2$ DM obstruction, explicit $(12,3,1)$-DM & $2$ MOLS($12$), MacNeish $\sqrt{n}$ threshold, and Bruck–Ryser / Shrikhande upper bounds | `python erdos-724-mols/verify_724.py` (`0.01 s`) |
| **#969** | [`erdos-969-squarefree-error/`](erdos-969-squarefree-error/) | Explicit unconditional bound $\|E(x)\| < \frac{32}{25}\sqrt{x} + \frac{3518}{225} < 1.28\sqrt{x} + 16$ ($x \ge 36$) via finite-sieve Abel summation, and jump bound | `python erdos-969-squarefree-error/verify_969.py` (`1.2 s`) |

## Pure Lean 4 Formalizations (`lean/`)

Zero-dependency Lean 4 (`v4.37.1`, no mathlib, no `sorry`, no `native_decide`) proofs verified with `lake build` (**13 jobs, ~1 s**):

- [`lean/Erdos893.lean`](lean/Erdos893.lean) — `fermat_not_square`, kernel-verified proper divisors for all `F_5..F_19` (plus `F_21, F_23`), `deficit_eq_64`, `surplus_pos`, `b9_factor`.
- [`lean/Erdos812.lean`](lean/Erdos812.lean) — `double_transfer` (exact factor-of-2 lemma for all `n ≥ 2, h ≥ 1`), and exact integer proofs `wait_L5`, `wait_L6`, `wait_L7`, `wait_L8`.
- [`lean/Erdos1053.lean`](lean/Erdos1053.lean) — `geomSum_odd_factor`, `evenGeomSum_mod4`, exact parity/mod-4 lemmas, and `odd_transfer_gt`.

Run:
```bash
cd lean && lake build
```

## Status of Each Folder (Post-2026-12-25 Literature Audit)

- **Ready to submit (novel vs `/report/` and checked against literature):** `#893`, `#812`, `#1053` *(each with pure Python verifier + pure Lean 4 proof)*.
- **Kept as exposition / do not submit as novel partial bounds:** `#969` (superseded by Moser–MacLeod 1966 and Cohen–Dress–El Marraki), `#830` and `#724` (largely classical elementary/cited results).

## Earlier Standalone Repositories (Public Reviews Already Linked)

The following earlier submissions remain in their original repositories because public reviews on `erdosproblemaday.com` link directly to them:

- **#677** (`VERIFIED`): https://github.com/Mauricio-Leyva/erdos-677-linear-wedge
- **#891** (`PARTIAL`): https://github.com/Mauricio-Leyva/erdos-891-smooth-centres
- **#1082** (`PARTIAL`): https://github.com/Mauricio-Leyva/erdos-1082-distinct-distances
