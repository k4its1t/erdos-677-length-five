"""Exhaust the perfect-power product ratios using a centered Runge cutoff."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from math import gcd, isqrt, lcm, prod


def primes_through(limit):
    primes = []
    for value in range(2, limit + 1):
        if all(value % prime for prime in primes if prime * prime <= value):
            primes.append(value)
    return primes


def power_ratios(length):
    primes = primes_through(length)
    ratios = set()
    for power in primes:
        if length % power:
            continue
        bases = []
        for prime in primes:
            modulus = prime
            nonconstant = 0
            while modulus <= length:
                nonconstant += length % modulus != 0
                modulus *= prime
            if nonconstant >= power:
                bases.append((prime, nonconstant // power))
        for exponents in product(*(range(-exponent, exponent + 1) for _, exponent in bases)):
            numerator, denominator = 1, 1
            for (prime, _), exponent in zip(bases, exponents):
                if exponent > 0:
                    numerator *= prime ** (power * exponent)
                elif exponent < 0:
                    denominator *= prime ** (-power * exponent)
            if numerator > denominator:
                ratios.add((denominator, numerator))
    return sorted(ratios)


def root_floor(value, degree):
    if value < 2:
        return value
    upper = 1 << ((value.bit_length() + degree - 1) // degree)
    while True:
        update = ((degree - 1) * upper + value // upper ** (degree - 1)) // degree
        if update >= upper:
            return upper
        upper = update


def common_power(length, a, b):
    residual = a * b
    power = length
    for prime in primes_through(length):
        exponent = 0
        while residual % prime == 0:
            residual //= prime
            exponent += 1
        power = gcd(power, exponent)
    assert residual == 1 and power > 1
    return power


@lru_cache(maxsize=None)
def centered_tail(length, power):
    """Return an explicit bound for the first nonzero tail coefficient."""
    degree = length // power
    radius_inverse = 2 * length ** 2
    supremum = 2 ** degree
    truncation = degree // 2
    offsets = range(1 + length % 2, length, 2)
    moments = [sum(offset ** (2 * j) for offset in offsets)
               for j in range(1, 2 * truncation + 2)]
    coefficients = [Fraction(1)]
    for j in range(1, len(moments) + 1):
        coefficient = -sum(moments[ell - 1] * coefficients[j - ell]
                           for ell in range(1, j + 1)) / (power * j)
        coefficients.append(coefficient)
        if j <= truncation or not coefficient:
            continue
        denominator = lcm(*(part.denominator for part in coefficients[:truncation + 1]))
        monotone_bound = Fraction(32 * supremum * radius_inverse ** (j + 1), abs(coefficient))
        monotone_center = isqrt(monotone_bound.numerator // monotone_bound.denominator) + 1
        return j, radius_inverse, supremum, denominator, monotone_center
    raise ArithmeticError("the positive moment matrix forces a nonzero tail")


def maximum_later_start(length, a, b, power):
    small, large = root_floor(a, power), root_floor(b, power)
    assert small ** power == a and large ** power == b
    j, radius_inverse, supremum, denominator, monotone_center = centered_tail(length, power)
    growth = 2 * j - length // power
    magnitude_bound = 2 * supremum * radius_inverse ** j * denominator * (small + large)
    center_limit = max(monotone_center, root_floor(magnitude_bound, growth) + 1)
    return 4 * center_limit


def enclosing_farey_neighbors(numerator, denominator, order):
    """Find the reduced neighbors a/b <= numerator/denominator < c/d."""
    a, b, c, d = 0, 1, 1, 0
    while b + d <= order:
        left_error = numerator * b - denominator * a
        right_error = denominator * c - numerator * d
        if left_error >= right_error:
            steps = left_error // right_error
            if d:
                steps = min(steps, (order - b) // d)
            a, b = a + steps * c, b + steps * d
        else:
            steps = (order - d) // b
            if left_error:
                steps = min(steps, (right_error - 1) // left_error)
            c, d = c + steps * a, d + steps * b
    return a, b, c, d


def bounded_fractions(lower, upper, denominator, order):
    a, b, c, d = enclosing_farey_neighbors(lower, denominator, order)
    while c * denominator < d * upper:
        yield c, d
        steps = (order + b) // d
        a, b, c, d = c, d, steps * c - a, steps * d - b


def centered_product(length, center):
    return prod(center + offset for offset in range(1 - length, length, 2))


@lru_cache(maxsize=None)
def product_residues(length):
    filters = []
    for modulus in primes_through(max(127, 4 * length)):
        if modulus < max(101, 2 * length):
            continue
        values = [centered_product(length, center) % modulus for center in range(modulus)]
        filters.append((modulus, values))
    return filters


def find_equal_value(length, a, b, p, q, low, high, step=1):
    # We test a F(tp) - b F(tq) for t within this shell. Its sign changes
    # at most once, from positive to negative, by the decreasing ratio.
    index_low, index_high = 0, (high - low) // step
    while index_low <= index_high:
        middle = (index_low + index_high) // 2
        scale = low + step * middle
        u, v = scale * q, scale * p
        later = a * centered_product(length, v)
        earlier = b * centered_product(length, u)
        if later == earlier:
            return u, v
        if later > earlier:
            index_low = middle + 1
        else:
            index_high = middle - 1
    return None


def verify_ratio(length, a, b):
    power = common_power(length, a, b)
    maximum_start = maximum_later_start(length, a, b, power)
    maximum_center = 2 * maximum_start + length + 1
    denominator = 1 << (2 * maximum_center.bit_length() + 8)
    radicand = b * denominator ** length
    floor = root_floor(radicand // a, length)
    upper = floor + 1
    assert a * floor ** length < radicand < a * upper ** length
    tight_constant = (
        4 * (length ** 2 - 1) * (upper - denominator) + 9 * denominator - 1
    ) // (9 * denominator)
    filters = [
        (modulus, [a * value % modulus for value in values], [b * value % modulus for value in values])
        for modulus, values in product_residues(length)
    ]
    parity = (length + 1) % 2

    found = set()
    fractions_checked = 0
    shell_start = 1 << ((length + 1).bit_length() - 1)
    while shell_start <= maximum_center:
        shell_end = min(2 * shell_start - 1, maximum_center)
        constant = tight_constant if shell_start >= 2 * length else 4 * length ** 2
        lower = max(denominator, floor - constant * (denominator // shell_start ** 2))
        for p, q in bounded_fractions(lower, upper, denominator, shell_end):
            fractions_checked += 1
            if parity and (p % 2 == 0 or q % 2 == 0):
                continue
            low = max(shell_start, length + 1)
            low = max((low + q - 1) // q, (2 * length + p - q - 1) // (p - q))
            low += (parity - low) % 2
            high = min(shell_end // q, maximum_center // p)
            if high < low:
                continue
            if high - low <= 8:
                solution = None
                for scale in range(low, high + 1, 2):
                    u, v = scale * q, scale * p
                    if any(left[v % prime] != right[u % prime] for prime, left, right in filters):
                        continue
                    if a * centered_product(length, v) == b * centered_product(length, u):
                        solution = u, v
                        break
            else:
                solution = find_equal_value(length, a, b, p, q, low, high, step=2)
            if solution is None:
                continue
            u, v = solution
            if (u - length - 1) % 2 or (v - length - 1) % 2:
                continue
            n, m = (u - length - 1) // 2, (v - length - 1) // 2
            if m >= n + length:
                found.add((n, m))
        shell_start *= 2

    collisions = [
        (n, m) for n, m in sorted(found)
        if lcm(*range(n + 1, n + length + 1)) == lcm(*range(m + 1, m + length + 1))
    ]
    return {
        "length": length,
        "product_ratio": str(Fraction(b, a)),
        "common_power": power,
        "start_cutoff": maximum_start,
        "fractions_checked": fractions_checked,
        "disjoint_product_pairs": sorted(found),
        "lcm_collisions": collisions,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=33)
    parser.add_argument("--last", type=int, default=112)
    args = parser.parse_args()
    if not 2 <= args.first <= args.last:
        parser.error("expected 2 <= first <= last")
    results = 0
    for length in range(args.first, args.last + 1):
        for a, b in power_ratios(length):
            assert gcd(a, b) == 1
            result = verify_ratio(length, a, b)
            results += 1
            print(json.dumps(result), flush=True)
    print(f"Verified {results} product-ratio branches.", flush=True)


if __name__ == "__main__":
    main()
