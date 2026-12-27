"""Exact checks of the example constructions in PROOF.md, using only Python.

This tests finite identities. The general equivalence is proved in Lean.
Run with python verify_348.py or python -O verify_348.py.
"""


def require(ok, context):
    if not ok:
        raise AssertionError(context)


def interval(total):
    """Bit x records membership of x in [0, total]."""
    return (1 << (total + 1)) - 1


def add(mask, value):
    return mask | (mask << value)


def check_holes(mask, total, holes, context):
    missing = interval(total) ^ mask
    expected = sum(1 << h for h in holes)
    require(missing == expected, context)


def block(mask, total, split):
    """Check each step, including the temporary missing middle sum."""
    check_holes(mask, total, {1, total - 1}, ("entry", total))
    if split:
        mask = add(mask, total - 2)
        check_holes(mask, 2*total - 2, {1, total - 1, 2*total - 3},
                    ("split, first step", total))
        mask = add(mask, total - 1)
        total = 3*total - 3
    else:
        mask = add(mask, total - 3)
        total = 2*total - 3
    check_holes(mask, total, {1, total - 1}, ("exit", total, split))
    return mask, total


def check_blocks():
    seed = 1
    for value in (2, 3, 4):
        seed = add(seed, value)
    check_holes(seed, 9, {1, 8}, "seed")
    for total in range(9, 513):
        mask = interval(total) ^ (1 << 1) ^ (1 << (total - 1))
        for split in (False, True):
            block(mask, total, split)
    for pattern in ("00000000", "11111111", "01001101"):
        mask, total = seed, 9
        for digit in pattern:
            mask, total = block(mask, total, digit == "1")
    print("Both block identities hold for totals 9 through 512 and three iterated examples.")


def check_sharpness():
    for t in range(2, 65):
        terms = [t] * (2*t) + list(range(t + 1, 2*t))
        mask, total = 1, sum(terms)
        for term in terms:
            mask = add(mask, term)
        last = terms[-1]
        for _ in range(3):
            boundary = set(range(1, t)) | set(range(total - t + 1, total))
            check_holes(mask, total, boundary, ("base", t, total))
            x = total - t + 1
            a = x - t + 1
            require(last <= a < x and total - a == 2*t - 2, ("order", t))
            mask = add(mask, a)
            boundary = set(range(1, t)) | set(range(2*x - t + 1, 2*x))
            check_holes(mask, 2*x, boundary | {x}, ("middle", t, x))
            mask, total, last = add(mask, x), 3*x, x
            boundary = set(range(1, t)) | set(range(total - t + 1, total))
            check_holes(mask, total, boundary, ("restored", t, total))
    print("Checked the sharpness construction for T = 2 through 64, three blocks each.")


def check_obstruction():
    # With arbitrary holes in a finite mask, e must also rule out S-e.
    # Generate actual prefix sums so reflection holds automatically.
    from itertools import combinations_with_replacement

    count = 0
    for terms in combinations_with_replacement(range(1, 8), 5):
        mask, total = 1, sum(terms)
        for term in terms:
            mask = add(mask, term)
        for nxt in range(terms[-1], total + 1):
            after = add(mask, nxt)
            # Values below nxt cannot be supplied by any nondecreasing tail.
            for e in range(1, min(nxt, total - nxt)):
                f = total - nxt - e
                if f >= nxt or ((mask >> e) & 1) or ((mask >> f) & 1):
                    continue
                require(not ((after >> (total - e)) & 1), (terms, nxt, e, f))
                count += 1
    require(count > 0, "empty obstruction test")
    print(f"Checked {count} instances of the two-hole obstruction.")


if __name__ == "__main__":
    check_blocks()
    check_sharpness()
    check_obstruction()
