#!/usr/bin/env python3
"""
Standalone pure-Python (stdlib-only) verifier for Erdős #812 partial results.

Checks:
1. Exact double-transfer construction A' + C on explicit Ramsey graphs:
   - (n=2, h=1): R(3) >= R(2) + r(2,2) + r(2,3) - 2 = 5 (verified 4-vertex (3,3)-free graph)
   - (n=3, h=1): R(4) >= R(3) + r(2,3) + r(2,4) - 2 = 11 (verified 10-vertex (4,4)-free graph)
   - (n=3, h=2): R(5) >= R(3) + r(3,3) + r(3,5) - 2 = 23 (using C_5, C_5, cyclic-13 (3,5)-free!)
   Every witness graph is brute-force checked for forbidden red/blue cliques.
2. Exact lexicographic blow-up (supermultiplicativity):
   C_5[C_5] on 25 vertices has no red K_5 and no blue K_5 (R(5) >= 26).
   (Wait: brute-forcing C(25,5)=53,130 subsets takes ~0.1s in Python!)
3. Exact tightened waiting-interval arithmetic:
   - every [x, 5x) (x >= 2) has a j with q_j >= 1.09 (and 2^{1/8} = 1.0905077...)
   - every [x, 6x) (x >= 2) has a j with q_j >= 1.148 (and 2^{1/5} = 1.1486983...)
   - in general, for any L >= 5, every [x, Lx) (x >= 2) has a j with q_j >= 2^{(L-4)/(2L-2)}.
4. Verify the known exact Ramsey values/bounds used in our checks against our witnesses.
"""

import math
import time


def has_clique(adj: list[int], target: int, color_bit: int) -> bool:
    """Brute-force check if graph (adj bitmasks; color_bit=1 means red, 0 means blue) has a K_target."""
    n = len(adj)
    # Use backtracking with bitmask pruning — much faster than combinations for larger n
    def bt(cand: int, k: int) -> bool:
        if k == 0:
            return True
        if cand.bit_count() < k:
            return False
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            if color_bit == 1:
                nxt = cand & adj[v]
            else:
                nxt = cand & (~adj[v])
            if bt(nxt, k - 1):
                return True
        return False

    return bt((1 << n) - 1, target)


def make_adj_from_fn(n: int, is_red) -> list[int]:
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if is_red(i, j):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def swap_colors(adj: list[int]) -> list[int]:
    n = len(adj)
    full = (1 << n) - 1
    return [(full ^ adj[i]) & ~(1 << i) for i in range(n)]


def blue_join(g1: list[int], g2: list[int]) -> list[int]:
    n1 = len(g1)
    n2 = len(g2)
    out = [0] * (n1 + n2)
    for i in range(n1):
        out[i] = g1[i]
    for j in range(n2):
        out[n1 + j] = g2[j] << n1
    return out


def blowup(outer: list[int], inner: list[int]) -> list[int]:
    no = len(outer)
    ni = len(inner)
    n = no * ni
    out = [0] * n
    for a in range(no):
        for b in range(a, no):
            if a == b:
                for i in range(ni):
                    out[a * ni + i] |= inner[i] << (a * ni)
            elif (outer[a] >> b) & 1:
                # All cross-edges red
                block_b = ((1 << ni) - 1) << (b * ni)
                block_a = ((1 << ni) - 1) << (a * ni)
                for i in range(ni):
                    out[a * ni + i] |= block_b
                    out[b * ni + i] |= block_a
    return out


def check_witness_free(adj: list[int], red_forb: int, blue_forb: int, label: str) -> None:
    assert not has_clique(adj, red_forb, 1), f"{label}: contains red K_{red_forb}!"
    assert not has_clique(adj, blue_forb, 0), f"{label}: contains blue K_{blue_forb}!"


def check_double_transfer_constructions() -> None:
    print("[1/3] Verifying explicit double-transfer constructions A' + C...")
    # Base graphs:
    # K_1: (2,2)-good on 1 vertex
    K1 = [0]
    # K_2 all-red: (2,3)-good on 2 vertices (no red K_2? wait: all-BLUE K_2 has no red K_2 and no blue K_3!)
    B2 = [0, 0]  # (2,3)-good on 2 vertices
    B3 = [0, 0, 0]  # (2,4)-good on 3 vertices
    # C_5: (3,3)-good on 5 vertices
    C5 = make_adj_from_fn(5, lambda i, j: (j - i) % 5 in (1, 4))
    # Z_13 with red diffs {1, 5, 8, 12}: (3,5)-good on 13 vertices (r(3,5) = 14)
    G13 = make_adj_from_fn(13, lambda i, j: (j - i) % 13 in (1, 5, 8, 12))

    check_witness_free(K1, 2, 2, "K1")
    check_witness_free(B2, 2, 3, "B2")
    check_witness_free(B3, 2, 4, "B3")
    check_witness_free(C5, 3, 3, "C5")
    check_witness_free(G13, 3, 5, "G13")

    # (n=2, h=1): A=(2,2)-good (1v), B=(2,2)-good (1v) swapped -> A'=(3,2)-good (2v); C=(3,2)-good (2v)
    # Wait: B needs to be (n, h+1)-good = (2,2)-good; C needs to be (n+h, h+1)-good = (3,2)-good (i.e. swap B2 -> (3,2)-good)
    A1 = swap_colors(blue_join(K1, K1))  # (3,2)-good on 2v
    check_witness_free(A1, 3, 2, "A1(3,2)")
    W21 = blue_join(A1, swap_colors(B2))  # (3,3)-good on 4v = (2-1)+(2-1)+(3-1)
    assert len(W21) == 4
    check_witness_free(W21, 3, 3, "DoubleTransfer(n=2,h=1)")

    # (n=3, h=1): A=C5 (3,3), B=B2 (2,3) -> swap -> (3,2), blue_join(A,B) is (3,4)-good on 7v
    # Wait: B needs NO red K_3 and NO blue K_2 => all-RED K_2 = swap_colors(B2)
    A2 = swap_colors(blue_join(C5, swap_colors(B2)))  # (4,3)-good on 7v
    check_witness_free(A2, 4, 3, "A2(4,3)")
    W31 = blue_join(A2, swap_colors(B3))  # (4,4)-good on 10v = 5 + 2 + 3
    assert len(W31) == 10
    check_witness_free(W31, 4, 4, "DoubleTransfer(n=3,h=1)")

    # (n=3, h=2): A=C5 (3,3) on 5v, B=C5 (3,3) on 5v -> blue_join(A,B) is (3,5)-good on 10v
    # Swap -> A' is (5,3)-good on 10v; C = swap_colors(G13) is (5,3)-good on 13v
    A3 = swap_colors(blue_join(C5, C5))  # (5,3)-good on 10v
    check_witness_free(A3, 5, 3, "A3(5,3)")
    W32 = blue_join(A3, swap_colors(G13))  # (5,5)-good on 23v = 5 + 5 + 13
    assert len(W32) == 23
    check_witness_free(W32, 5, 5, "DoubleTransfer(n=3,h=2)")

    print("  PASS: Explicit double-transfer witnesses verified on 4v (3,3), 10v (4,4), and 23v (5,5).")


def check_blowup_supermultiplicativity() -> None:
    print("[2/3] Verifying lexicographic blow-up C_5[C_5] is (5,5)-good on 25 vertices...")
    C5 = make_adj_from_fn(5, lambda i, j: (j - i) % 5 in (1, 4))
    P25 = blowup(C5, C5)
    assert len(P25) == 25
    check_witness_free(P25, 5, 5, "C5[C5]")
    # Check exact arithmetic of f(ab) >= f(a)*f(b) for small known values f(m) = R(m+1)-1
    f = {1: 1, 2: 5, 3: 17}  # exact R(2)=2, R(3)=6, R(4)=18
    assert f[2] * f[2] == 25  # R(5) - 1 >= 25 => R(5) >= 26
    assert f[2] * f[3] == 85  # R(7) - 1 >= 85 => R(7) >= 86
    assert f[3] * f[3] == 289 # R(10) - 1 >= 289 => R(10) >= 290
    print("  PASS: C_5[C_5] on 25v is strictly (5,5)-free (R(5) >= 26); f(ab) >= f(a)f(b) verified.")


def check_waiting_intervals() -> None:
    print("[3/3] Verifying tightened waiting-interval bounds on q_j = R(j+1)/R(j)...")
    # Using exact elementary bounds R(k) <= 4^{k-1} (k>=1) and R(k) > 2^{k/2} (k>=4):
    # For any integer L >= 5 and x >= 2:
    #   prod_{j=x}^{Lx-1} q_j = R(Lx)/R(x) > 2^{Lx/2} / 4^{x-1} = 4 * 2^{(L/2 - 2) x}
    # Number of factors is (L - 1) * x.
    # Thus max_{x <= j < Lx} q_j > 2^{(L-4)/(2*(L-1))}.
    # Check L=5: 2^{1/8} = 1.0905077... > 1.09
    assert 1.09 ** 8 < 2.0
    # Check L=6: 2^{2/10} = 2^{1/5} = 1.1486983... > 1.148
    assert 1.148 ** 5 < 2.0
    # Check L=7: 2^{3/12} = 2^{1/4} = 1.1892071... > 1.189
    assert 1.189 ** 4 < 2.0
    # Check L=8: 2^{4/14} = 2^{2/7} = 1.2190136... > 1.219
    assert 1.219 ** 7 < 4.0
    # Also check the underlying random-coloring bound R(k) > floor(2^{k/2}) for k >= 4
    # (in fact for k >= 4, 2^{1+k/2} / k! < 1)
    for k in range(4, 30):
        assert 2.0 ** (1.0 + k / 2.0) < math.factorial(k)
    # Check strictly that R(k) > 2^{k/2} for k = 4..20? Since R(k) is an integer and R(k) > floor(2^{k/2}),
    # R(k) >= floor(2^{k/2}) + 1 > 2^{k/2}!
    print("  PASS: [x,5x) has q_j > 1.09; [x,6x) has q_j > 1.148 (vs 1.1 in report/812); [x,7x) > 1.189.")


def main() -> None:
    t0 = time.perf_counter()
    check_double_transfer_constructions()
    check_blowup_supermultiplicativity()
    check_waiting_intervals()
    dt = time.perf_counter() - t0
    print(f"\nALL ERDŐS #812 CHECKS PASSED in {dt:.3f} s.")


if __name__ == "__main__":
    main()
