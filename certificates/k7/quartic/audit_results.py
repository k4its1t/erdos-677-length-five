"""Cross-check the archived length-seven certificates with elementary tests."""

from ast import literal_eval
from itertools import zip_longest
import json
from math import gcd
from pathlib import Path

from flint import fmpz, nmod_mat, nmod_poly

from absolute_factors import block_indices, possible_orders
from Erdos677LengthSevenQuartic import ContinuedFractions, all_ratios, available_library
from hasse_witt import good, matrix, power_table


HERE = Path(__file__).resolve().parent


def archived(pattern, expected, read_line=json.loads):
    rows = [read_line(line) for path in HERE.glob(pattern)
            for line in path.read_text().splitlines() if line]
    assert len(rows) == len(expected)
    assert {row["ratio"] for row in rows} == expected
    return rows


def euclid(num, den):
    while den:
        coefficient, remainder = divmod(num, den)
        yield coefficient
        num, den = den, remainder


def cross_check_cfrac(pairs):
    fractions = ContinuedFractions(available_library())
    target = (fmpz(10)**100 + 4)**2
    denominator = fmpz(1) << (2 * target.bit_length() + 128)
    for a, b in pairs:
        value = b*b * denominator**7
        floor = (value // (a*a)).root(7)
        assert a*a * floor**7 < value < a*a * (floor+1)**7
        count = maximum = previous = 0
        current = 1
        for left, right in zip_longest(euclid(floor, denominator),
                                       euclid(floor+1, denominator)):
            if left is None or right is None or left != right or not 1 <= left < 2**55:
                break
            count += 1
            maximum = max(maximum, left)
            previous, current = current, left*current + previous
        expected = count, maximum, current > target
        assert expected == fractions.certify_prefix(floor, denominator, target)


def affine_count(scale, ratio, prime):
    counts = [0] * prime
    for x in range(prime):
        square = scale * x*x % prime
        value = x * (square-1) * (square-4) * (square-9) % prime
        counts[value] += 1
    return sum(count * counts[ratio*value % prime] for value, count in enumerate(counts))


def traces(a, b, prime):
    ratio = b * pow(a, -1, prime) % prime
    infinity = sum(pow(z, 7, prime) == ratio for z in range(prime))
    nonsquare = next(z for z in range(2, prime) if pow(z, (prime-1)//2, prime) != 1)
    curve = affine_count(1, ratio, prime) + infinity
    twist = affine_count(nonsquare, ratio, prime) + infinity
    assert (curve + twist) % 2 == 0
    quotient = (curve + twist) // 2
    return {6: (1 + prime - quotient) % prime, 9: (quotient - curve) % prime,
            15: (1 + prime - curve) % prime}


def check_absolute(rows):
    orders = {d: possible_orders(d) for d in (6, 9)}
    for row in rows:
        b, a = map(int, row["ratio"].split("/"))
        assert set(row["factors"]) == {"6", "9"}
        for indices in block_indices():
            degree = len(indices)
            prime, multiplier, coefficients = row["factors"][str(degree)]
            assert good(a, b, prime)
            entries = matrix(a, b, prime, power_table(prime))
            assert all(entries[i, j] == 0 for i in indices
                       for j in range(15) if j not in indices)
            poly = nmod_mat([[entries[i, j] for j in indices] for i in indices], prime).charpoly()
            assert list(map(int, poly)) == coefficients
            assert -coefficients[degree-1] % prime == traces(a, b, prime)[degree]
            x = nmod_poly([0, 1], prime)
            assert poly[0] and x.pow_mod(prime**degree, poly) == x
            divisors = (2, 3) if degree == 6 else (3,)
            for divisor in divisors:
                assert poly.gcd(x.pow_mod(prime**(degree//divisor), poly)-x).degree() == 0
            assert multiplier == gcd(prime**degree-1, orders[degree])
            for exponent in range(1, degree):
                assert x.pow_mod((prime**exponent-1)*multiplier, poly) != 1


def check_dimensions(rows):
    for row in rows:
        b, a = map(int, row["ratio"].split("/"))
        possible = set(range(16))
        for witness in row["witnesses"]:
            prime = witness["prime"]
            assert good(a, b, prime)
            h = matrix(a, b, prime, power_table(prime)).charpoly()
            assert list(map(int, h)) == witness["polynomial"]
            assert -int(h[14]) % prime == traces(a, b, prime)[15]
            _, factors = h.factor()
            degrees = [f.degree() for f, count in factors for _ in range(count)]
            assert sorted(degrees) == witness["degrees"]
            options = {0}
            for degree in degrees:
                options |= {j+degree for j in options}
            possible &= options
        assert sorted(possible) == row["dimension_options"] == [0, 6, 9, 15]


def main():
    pairs = all_ratios()
    expected = {f"{b}/{a}" for a, b in pairs}
    assert len(expected) == 22
    prior = archived("prior/length-seven-1000.log", expected, literal_eval)
    assert all(row["directions"] > 0 and not row["disjoint_product_pairs"] for row in prior)
    cf = archived("results/five-million-part-*.jsonl", expected)
    assert all(row["covered"] and row["common_terms"] > 0 for row in cf)
    assert sum(row["common_terms"] for row in cf) == 426_919_996
    assert max(row["max_term"] for row in cf) == 722_727_729 < 2**55
    weights = archived("results/weight-part-*.jsonl", expected)
    assert all(row["degree"] <= 967 and row["terms"] > 0 for row in weights)
    cutoff_bits = max(row["cutoff_bits"] for row in weights)
    assert cutoff_bits == 126_575 and 2**cutoff_bits < 10**40_000
    cross_check_cfrac(pairs)
    check_absolute(archived("results/absolute-factors.jsonl", expected))
    check_dimensions(archived("results/jacobian-dimensions.jsonl", expected))
    print("22 ratios verified: archive coverage, Euclidean continued fractions at 100 digits,")
    print("Rabin irreducibility, root-of-unity tests, and independent point-count traces.")


if __name__ == "__main__":
    main()
