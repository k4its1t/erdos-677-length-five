"""Exact finite search for Erdős #677, with no cap on the later start.

The range is 0 <= n <= 10**exponent and m >= n+k for each selected length k.
The defaults check lengths 6 through 14 via standard-library integer arithmetic.

If b/a is a possible product ratio and L <= x <= U is a band of doubled
centers, put G(x) = centered_product(x, k) / x**k. Positivity and monotonicity
of G give (b/a)*G(L) <= (y/x)**k <= b/a for an equal-LCM candidate.
Each row certifies rational bounds for y/x and enumerates all integer pairs
between those bounds by the residue of a short linear combination of x and y.
"""

from argparse import ArgumentParser
from itertools import accumulate
from math import gcd, lcm, prod


def periodic_defects(length):
    """P(n,k)/M(n,k) via the gcd at each successive lcm step."""
    prefix_lcms = tuple(accumulate(range(1, length), lcm))
    period = prefix_lcms[-1]
    return [prod(gcd(n + j, q) for j, q in enumerate(prefix_lcms, 2))
            for n in range(period)]


def product_ratios(defects):
    values = set(defects)
    ratios = set()
    for low in values:
        for high in values:
            if low < high:
                divisor = gcd(low, high)
                ratios.add((low // divisor, high // divisor))
    return sorted(ratios)


def scaled_root(a, b, length, scale):
    """Return the floor of scale*(b/a)**(1/length)."""
    target = b * scale**length
    lower, upper = scale, 2 * scale
    while a * upper**length <= target:
        upper *= 2
    while lower + 1 < upper:
        middle = (lower + upper) // 2
        if a * middle**length <= target:
            lower = middle
        else:
            upper = middle
    return lower


def convergents(numerator, denominator):
    previous_num, num = 0, 1
    previous_den, den = 1, 0
    while denominator:
        digit, remainder = divmod(numerator, denominator)
        previous_num, num = num, digit * num + previous_num
        previous_den, den = den, digit * den + previous_den
        yield num, den
        numerator, denominator = denominator, remainder


def centered_product(x, length):
    return prod(range(x - length + 1, x + length, 2))


def choose_row(low, high, low_num, low_den, high_num, high_den, approximations):
    best = None
    for num, den in approximations:
        if den > 8 * high:
            break
        # For low <= x <= high and low_num/low_den < y/x < high_num/high_den,
        # these positive margins give -below < num*x-den*y < above.
        below = max(1, ((den * high_num - num * high_den) * high) // high_den + 1)
        above = max(1, ((num * low_den - den * low_num) * high) // low_den + 1)
        cost = (below + above - 1) * (high // den - low // den + 1)
        row = (cost, den, num, below, above)
        if best is None or row < best:
            best = row
    return best


def ratio_search(length, bound, defects, a, b, minimum_gap):
    shift = length + 1
    cap = 2 * bound + shift
    scale = 10 ** (2 * len(str(cap)) + 10)
    numerator = scaled_root(a, b, length, scale)
    approximations = list(convergents(numerator, scale))
    low = shift
    polynomial_checks = 0
    product_equalities, lcm_equalities = [], []
    while low <= cap:
        high = min(2 * low - 1, cap)
        value_at_low = centered_product(low, length)
        _, den, num, below, above = choose_row(
            low, high, numerator * value_at_low, scale * low**length,
            numerator + 1, scale, approximations)
        # Check the actual certificate inequalities independently of row choice.
        target = b * (den * high)**length
        if not (target < a * (num * high + below)**length and
                a * max(num * high - above, 0)**length * low**length
                < target * value_at_low):
            raise ArithmeticError(f"Invalid slope bounds at k={length}, n-center={low}")
        inverse = pow(num, -1, den)
        for remainder in range(1 - below, above):
            residue = inverse * remainder % den
            for quotient in range(low // den, high // den + 1):
                x = den * quotient + residue
                y = (num * x - remainder) // den
                if not (low <= x <= high and y >= x + 2 * minimum_gap):
                    continue
                if (x - shift) % 2 or (y - shift) % 2:
                    continue
                polynomial_checks += 1
                if a * centered_product(y, length) != b * centered_product(x, length):
                    continue
                n, m = (x - shift) // 2, (y - shift) // 2
                product_equalities.append((n, m))
                if a * defects[m % len(defects)] == b * defects[n % len(defects)]:
                    early = lcm(*range(n + 1, n + length + 1))
                    late = lcm(*range(m + 1, m + length + 1))
                    if early != late:
                        raise ArithmeticError(f"Inconsistent LCM check at k={length}, n={n}, m={m}")
                    lcm_equalities.append((n, m, early))
        low = high + 1
    return polynomial_checks, product_equalities, lcm_equalities


def search(length, bound, minimum_gap):
    defects = periodic_defects(length)
    ratios = product_ratios(defects)
    checks = 0
    product_equalities, lcm_equalities = set(), set()
    for a, b in ratios:
        count, products, equalities = ratio_search(length, bound, defects, a, b, minimum_gap)
        checks += count
        product_equalities.update(products)
        lcm_equalities.update(equalities)
    return len(ratios), checks, sorted(product_equalities), sorted(lcm_equalities)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--first-length", type=int, default=6)
    parser.add_argument("--last-length", type=int, default=14)
    parser.add_argument("--exponent", type=int, default=30)
    parser.add_argument("--include-overlap", action="store_true")
    args = parser.parse_args()
    if args.exponent < 0 or not 2 <= args.first_length <= args.last_length:
        parser.error("Require 2 <= first length <= last length and a nonnegative exponent.")
    bound = 10**args.exponent
    for length in range(args.first_length, args.last_length + 1):
        gap = 1 if args.include_overlap else length
        ratios, checks, products, equalities = search(length, bound, gap)
        print(f"k={length}, n<={bound}, m-n>={gap}: {ratios} ratios, {checks} product checks, "
              f"{len(products)} product equalities, {len(equalities)} LCM equalities", flush=True)
        if equalities:
            print(f"  (n, m, common LCM): {equalities}", flush=True)


if __name__ == "__main__":
    main()
