"""Exact auxiliary polynomials and bounded searches for Erdős 677 at k=7.

The reference run uses Python 3.12 and python-flint 0.9.0.
"""

from argparse import ArgumentParser
from functools import lru_cache, reduce
from math import gcd, isqrt, lcm

from flint import ctx, fmpq, fmpq_series, fmpz, fmpz_mat, fmpz_poly


P = fmpz_poly([0, -36, 0, 49, 0, -14, 0, 1])
PRECISION = 22
ctx.cap = PRECISION


@lru_cache(maxsize=None)
def coefficient_vector(site, scale):
    """Coefficients of (P(Z)-scale*T)/(Z-z_site(scale*T)) modulo T**22."""
    shift = fmpz_poly([site, 1])
    inverse = fmpq_series(P(shift).coeffs(), prec=PRECISION).reversion()
    root = site + fmpq_series([inverse[i] * scale ** i for i in range(PRECISION)], prec=PRECISION)
    quotient = [fmpq_series([], prec=PRECISION) for _ in range(7)]
    quotient[-1] = fmpq_series([1], prec=PRECISION)
    for power in range(5, -1, -1):
        quotient[power] = P[power + 1] + root * quotient[power + 1]
    assert (root * quotient[0]).coeffs() == [0, scale]
    return quotient


def clear_row(entries):
    denominator = lcm(*(int(entry.denominator) for entry in entries))
    integers = [int(entry * denominator) for entry in entries]
    common = reduce(gcd, integers, 0)
    return [value // common for value in integers] if common else integers


def auxiliary_polynomial(first, second, ratio):
    """Return G with local order >= 22 away from the selected site."""
    left = coefficient_vector(first, 1)
    right = coefficient_vector(second, ratio)
    products = [[u * v for v in right] for u in left]
    rows = [
        clear_row([products[u][v][PRECISION - 1 - j] for j in range(PRECISION)])
        for u in range(7) for v in range(7) if u + v >= 7
    ]
    basis, dimension = fmpz_mat(rows).nullspace()
    assert dimension > 0
    multiplier = fmpq_series(clear_row([fmpq(basis[j, 0]) for j in range(PRECISION)]),
                              prec=PRECISION)
    terms = []
    for u in range(7):
        for v in range(7):
            product = multiplier * products[u][v]
            for j in range(PRECISION):
                if product[j]:
                    assert 7 * j + u + v < 7 * PRECISION
                    terms.append((j, u, v, product[j]))

    # Expand only after clearing a single common denominator.
    common = lcm(*(int(coefficient.denominator) for _, _, _, coefficient in terms))
    powers = [P ** j for j in range(PRECISION)]
    columns = [fmpz_poly([]) for _ in range(7)]
    for j, u, v, coefficient in terms:
        shifted = powers[j].left_shift(u)
        columns[v] += fmpz(int(coefficient * common)) * shifted
    content = reduce(gcd, (int(c) for column in columns for c in column.coeffs()), 0)
    assert content
    return {
        (u, v): coefficient // content
        for v, column in enumerate(columns) for u, coefficient in enumerate(column.coeffs())
        if coefficient
    }


def alpha_interval(a, b, bits):
    denominator = fmpz(1) << bits
    radicand = b * denominator ** 7
    lower = (radicand // a).root(7)
    assert a * lower ** 7 < radicand < a * (lower + 1) ** 7
    return lower, lower + 1, denominator


def leading_value_lower_bound(a, b, terms, degree):
    leading = [(v, c) for (u, v), c in terms.items() if u + v == degree]
    bits = 64
    while True:
        left, right, denominator = alpha_interval(a, b, bits)
        low, high = fmpq(0), fmpq(0)
        for power, coefficient in leading:
            endpoints = [fmpq(coefficient * endpoint ** power, denominator ** power)
                         for endpoint in (left, right)]
            low += min(endpoints)
            high += max(endpoints)
        if low > 0:
            return low
        if high < 0:
            return -high
        bits *= 2


def cutoff_for_site(a, b, first, second, cell_bound):
    terms = auxiliary_polynomial(first, second, fmpq(b, a))
    degree = max(u + v for u, v in terms)
    assert degree < 7 * PRECISION
    height = max(abs(c) for c in terms.values())
    count = len(terms)
    leading = leading_value_lower_bound(a, b, terms, degree)
    no_zero = fmpq((64 * count + 2304) * height) / leading
    zero_bound = 2 * (no_zero.numerator // no_zero.denominator + 1)
    divisibility_bound = (
        fmpz(a * 720) ** (2 * PRECISION) * count * height
        * (1440 * fmpz(cell_bound)) ** PRECISION
    ).root(7 * PRECISION - degree) + 1
    return max(fmpz(16), zero_bound, divisibility_bound)


def convergents_with_next(a, b, limit):
    left, right, denominator = alpha_interval(a, b, 2 * limit.bit_length() + 128)
    left_den = right_den = denominator
    prior, current = (fmpz(0), fmpz(1)), (fmpz(1), fmpz(0))
    while left_den and right_den:
        a, left_rem = divmod(left, left_den)
        aa, right_rem = divmod(right, right_den)
        if a != aa:
            break
        if current[1]:
            if current[1] > limit:
                return
            yield prior, current, int(a)
        prior, current = current, (a * current[0] + prior[0], a * current[1] + prior[1])
        left, left_den = left_den, left_rem
        right, right_den = right_den, right_rem
    raise ArithmeticError("the exact interval ended before the denominator cutoff")


def nearby_nonconvergents(prior, current, next_coefficient, limit):
    old_p, old_q = prior
    p, q = current
    next_q = next_coefficient * q + old_q
    for s in range(-4, 5):
        if s == 0:
            continue
        rs = set(range(-4, 13))
        if s == 1:
            rs.update(range(next_coefficient - 8, next_coefficient))
        low, high = sorted((s * next_coefficient, s * (next_coefficient + 1)))
        for r in rs:
            if gcd(r, s) != 1:
                continue
            denominator = r * q + s * old_q
            if not q <= denominator < next_q or denominator > limit:
                continue
            distance = max(low - r, r - high, 0)
            if distance * denominator > 4 * (next_q + q):
                continue
            yield r * p + s * old_p, denominator


def modular_filters(a, b):
    for prime in (101, 103, 107, 109, 113, 127):
        residues = [int(P(z) % prime) for z in range(prime)]
        yield prime, [a * r % prime for r in residues], [b * r % prime for r in residues]


def exact_search(a, b, limit):
    # The proof uses 0 < alpha-Y/X < 4/X**2 at every disjoint solution.
    filters = list(modular_filters(a, b))
    found = set()
    candidates = products_checked = 0

    def test_direction(p, q, upper_scale):
        nonlocal candidates, products_checked
        if p <= q:
            return
        candidates += 1
        low = max(1, (7 + q - 1) // q, (7 + p - q - 1) // (p - q))
        high = min(upper_scale, limit // p)
        constant = 36 * (b * q - a * p)
        for scale in range(int(low), int(high) + 1):
            if constant % (scale * scale):
                continue
            u, v = scale * q, scale * p
            if any(left[int(v % prime)] != right[int(u % prime)]
                   for prime, left, right in filters):
                continue
            products_checked += 1
            if a * P(v) == b * P(u):
                found.add((int(u - 4), int(v - 4)))

    for prior, current, next_coefficient in convergents_with_next(a, b, limit):
        test_direction(*current, isqrt(4 * (next_coefficient + 2)))
        for p, q in nearby_nonconvergents(prior, current, next_coefficient, limit):
            test_direction(p, q, 2)
    return candidates, products_checked, sorted(found)


def all_ratios():
    return [(a, b) for a in range(1, 61) for b in range(a + 1, 61)
            if 60 % (a * b) == 0 and gcd(a, b) == 1]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cell-digits", type=int, default=1000,
                        help="exclude a packet weight at most 10 to this power")
    parser.add_argument("--ratio", type=str, choices=[f"{b}/{a}" for a, b in all_ratios()],
                        help="verify one branch")
    args = parser.parse_args()
    if args.cell_digits < 0:
        parser.error("cell-digits must be nonnegative")
    assert 9 ** 7 > 60 * 5 ** 7 and 49 * (9 ** 2 - 5 ** 2) < 80 * 9 * 5
    cell_bound = 10 ** args.cell_digits
    sites = [(i, j) for i in range(-3, 4) for j in range(-3, 4) if (i, j) <= (-i, -j)]
    for a, b in all_ratios():
        if args.ratio is not None and args.ratio != f"{b}/{a}":
            continue
        bound = max(cutoff_for_site(a, b, i, j, cell_bound) for i, j in sites)
        directions, checked, solutions = exact_search(a, b, bound)
        print({"ratio": f"{b}/{a}", "bound_bits": bound.bit_length(),
               "directions": directions, "products_checked": checked,
               "disjoint_product_pairs": solutions}, flush=True)


if __name__ == "__main__":
    main()
