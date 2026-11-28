"""Exact continued-fraction check of the length-five collision equations.

The proof note gives the uniform 11/(10 x^2) approximation and the
Worley–Dujella coverage argument. All arithmetic here is integer arithmetic.
"""

from argparse import ArgumentParser
from collections import deque
import json

from flint import fmpz


PAIRS = ((3, 4), (2, 3), (1, 2), (1, 3), (1, 4), (1, 6), (1, 12))
DEFECT = (2, 12, 6, 8, 6, 12, 2, 24, 6, 4, 6, 24)
PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
          67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131)
COMBINATIONS = ((1, 1), (1, -1), (1, 2), (1, -2), (2, 1), (2, -1))


def product(x):
    return x * (x*x - 1) * (x*x - 4)


def defect(x):
    return DEFECT[int((x-3) % 12)]


def coefficients(a, b, p, q):
    return b*q**5 - a*p**5, b*q**3 - a*p**3, b*q - a*p


def residue_filter(a, b):
    table = []
    for q in range(12):
        valid = set()
        for p in range(12):
            A, B, C = coefficients(a, b, p, q)
            if any(a*defect(p*h) == b*defect(q*h)
                   and (A*h**4 - 5*B*h*h + 4*C) % 12 == 0
                   for h in range(12)):
                valid.add(p)
        table.append(valid)
    return 12, table


def prime_filter(a, b, ell):
    squares = {h*h % ell for h in range(ell)}
    directions = set()
    for t in range(ell):
        A, B, C = (c % ell for c in coefficients(a, b, t, 1))
        if any((A*h*h - 5*B*h + 4*C) % ell == 0 for h in squares):
            directions.add(t)
    at_infinity = any((h*h - 5*h + 4) % ell == 0 for h in squares)
    assert at_infinity
    return ell, [set(range(1, ell))] + [{t*q % ell for t in directions} for q in range(1, ell)]


def certified_convergents(a, b, bound):
    denominator = fmpz(1) << (2*bound.bit_length() + 256)
    radicand = b * denominator**5
    numerator = (radicand // a).root(5)
    assert a*numerator**5 < radicand < a*(numerator+1)**5
    left, left_den = numerator, denominator
    right, right_den = numerator+1, denominator
    prev, cur = (fmpz(0), fmpz(1)), (fmpz(1), fmpz(0))
    yield cur
    while left_den and right_den:
        first, rem_left = divmod(left, left_den)
        second, rem_right = divmod(right, right_den)
        if first != second:
            break
        prev, cur = cur, (first*cur[0]+prev[0], first*cur[1]+prev[1])
        yield cur
        left, left_den = left_den, rem_left
        right, right_den = right_den, rem_right


def roots_for_scale(a, b, p, q):
    A, B, C = coefficients(a, b, p, q)
    if A <= 0:
        return
    delta = 25*B*B - 16*A*C
    if delta < 0 or not delta.is_square():
        return
    d = delta.sqrt()
    for w in {5*B+d, 5*B-d}:
        square, rem = divmod(w, 2*A)
        if not rem and square > 0 and square.is_square():
            yield square.sqrt()


def solve_case(a, b, bound):
    filters = [residue_filter(a, b)] + [prime_filter(a, b, ell) for ell in PRIMES]
    starts = set()
    fractions_tested = 0
    exact_tests = 0
    expansion_terms = 0
    window = deque(maxlen=4)
    for point in certified_convergents(a, b, bound):
        window.append(point)
        expansion_terms += 1
        if len(window) == 4 and window[0][1] > bound:
            break
        if len(window) < 2:
            continue
        p0, q0 = window[-2]
        p1, q1 = window[-1]
        candidates = [(p1, q1)]
        candidates.extend((r*p1+s*p0, r*q1+s*q0) for r, s in COMBINATIONS)
        for p, q in candidates:
            if q < 0:
                p, q = -p, -q
            if q <= 0 or q > bound or p <= q or p >= 2*q:
                continue
            fractions_tested += 1
            if not all(int(p % ell) in good[int(q % ell)] for ell, good in filters):
                continue
            exact_tests += 1
            for h in roots_for_scale(a, b, p, q):
                x, y = h*q, h*p
                if 100 <= x <= bound and a*defect(y) == b*defect(x):
                    assert a*product(y) == b*product(x)
                    starts.add((int(x-3), int(y-3)))
    else:
        raise ArithmeticError("continued-fraction interval exhausted before the stopping bound")

    # For the small range, y < alpha*x < 2*x is enough.
    for x in range(3, min(100, int(bound)+1)):
        for y in range(x+1, 2*x):
            if a*defect(y) == b*defect(x) and a*product(y) == b*product(x):
                starts.add((x-3, y-3))
    return {
        "ratio": f"{b}/{a}", "terms": expansion_terms,
        "fractions_tested": fractions_tested, "exact_tests": exact_tests,
        "equal_lcm_starts": sorted(starts),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=10000,
                        help="verify the earlier starting parameter n up to 10**digits")
    args = parser.parse_args()
    if args.digits < 2:
        parser.error("--digits must be at least 2")
    bound = fmpz(10)**args.digits + 3
    results = []
    for a, b in PAIRS:
        record = solve_case(a, b, bound)
        results.append(record)
        print(json.dumps(record), flush=True)
    all_pairs = sorted(pair for record in results for pair in record["equal_lcm_starts"])
    assert all_pairs == [(0,1), (4,5), (9,10), (14,15)]
    print(f"All seven cases verified for n <= 10**{args.digits}, with no bound on m.")


if __name__ == "__main__":
    main()
