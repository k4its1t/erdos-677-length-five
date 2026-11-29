"""Certified local Abel–Jacobi log minors for the length-seven product curves."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, product
import json
from math import gcd

from flint import fmpz_mat, fmpz_mod_poly_ctx, fmpz_poly


ROOTS = tuple(range(-3, 4))
PRODUCT_POLY = fmpz_poly([0, -36, 0, 49, 0, -14, 0, 1])
DIFFERENTIALS = [(i, j) for i, j in product(range(5), repeat=2) if i+j <= 4]


def valuation(n, prime):
    n = abs(n)
    if not n:
        raise ValueError("valuation of zero")
    result = 0
    while n % prime == 0:
        n //= prime
        result += 1
    return result


def log_floor(n, prime):
    result = 0
    while n >= prime:
        n //= prime
        result += 1
    return result


def shift_factor(n, prime):
    exponent = valuation(n, prime)
    return exponent, n // prime**exponent


def invert_series(poly, ring, order):
    modulus = int(ring.modulus())
    argument = ring([0, 1])
    inverse = ring([0, pow(int(poly[1]), -1, modulus)])
    derivative = poly.derivative()
    precision = 2
    while precision < order:
        precision = min(2 * precision, order)
        error = (poly.compose(inverse) - argument).truncate(precision)
        reciprocal = derivative.compose(inverse).inverse_series_trunc(precision)
        inverse = (inverse - error * reciprocal).truncate(precision)
    assert (poly.compose(inverse) - argument).truncate(order).is_zero()
    return inverse


class DiscIntegrals:
    def __init__(self, prime, accuracy):
        self.prime = prime
        self.accuracy = accuracy
        self.modulus = prime**accuracy
        self.terms = accuracy
        while self.terms - log_floor(7*self.terms + 5, prime) < accuracy:
            self.terms += 1
        top = 7*(self.terms-1) + 5
        self.loss = max(log_floor(7*d+5, prime)-d for d in range(self.terms))
        self.ring = fmpz_mod_poly_ctx(prime**(accuracy+log_floor(top, prime)))
        self.integration = [None]
        for j in range(1, top+1):
            exponent, unit = shift_factor(j, prime)
            self.integration.append((prime**exponent, pow(unit, -1, self.modulus)))

    @lru_cache(maxsize=None)
    def normalized_inverse(self, dependent):
        prime = self.prime
        derivatives = [valuation(dependent-r, prime) for r in ROOTS if r != dependent]
        derivative_level = sum(derivatives)
        scale = 1 + max(derivatives)
        divisor = prime**(derivative_level+scale)
        coefficients = PRODUCT_POLY(fmpz_poly([dependent, prime**scale])).coeffs()
        assert all(coefficient % divisor == 0 for coefficient in coefficients)
        scaled_p = self.ring([coefficient // divisor for coefficient in coefficients])
        inverse = invert_series(scaled_p, self.ring, self.terms+1)
        for d in range(1, self.terms+1):
            assert int(inverse[d]) % prime**(d-1) == 0
        coordinate = dependent + prime**scale * inverse
        integrands = tuple((coordinate.pow_trunc(i, self.terms)*inverse.derivative())
                           .truncate(self.terms) for i in range(5))
        return derivative_level, scale, integrands

    @lru_cache(maxsize=None)
    def chart(self, numerator, denominator, dependent, first, scale):
        prime = self.prime
        en, un = shift_factor(numerator, prime)
        ed, ud = shift_factor(denominator, prime)
        derivative_level, h, integrands = self.normalized_inverse(dependent)
        coordinate = fmpz_poly([first, prime**scale])
        raw = PRODUCT_POLY(coordinate).coeffs()
        exponent = derivative_level + h + ed - en
        divisor = prime**max(0, exponent)
        if any(coefficient % divisor for coefficient in raw):
            return None
        factor = un * pow(ud, -1, int(self.ring.modulus())) * prime**max(0, -exponent)
        inner = self.ring([factor*(coefficient//divisor) for coefficient in raw])
        assert not inner[0]
        return [function.compose(inner) for function in integrands], self.ring(coordinate.coeffs())

    def on_chart(self, chart, endpoint, swapped):
        integrands, coordinate = chart
        powers = [coordinate**i for i in range(5)]
        value = []
        scaled = self.prime**self.loss
        for i, j in DIFFERENTIALS:
            dependent, free = (j, i) if swapped else (i, j)
            integrand = integrands[dependent] * powers[free]
            total = 0
            for degree in range(integrand.degree(), -1, -1):
                c = int(integrand[degree])*scaled
                divisor, inv = self.integration[degree+1]
                assert c % divisor == 0
                total = (total*endpoint + (c//divisor)*inv) % self.modulus
            value.append(total*endpoint % self.modulus)
        return value

    def grid_rows(self, a, b):
        rows = []
        pairs = list(combinations(ROOTS, 2))
        for swapped, dependent, (first, second) in product((False, True), ROOTS, pairs):
            scale = valuation(second-first, self.prime)
            if not scale:
                continue
            numerator, denominator = (b, a) if swapped else (a, b)
            chart = self.chart(numerator, denominator, dependent, first, scale)
            if chart is None:
                continue
            endpoint = (second-first)//self.prime**scale
            start = (first, dependent) if swapped else (dependent, first)
            end = (second, dependent) if swapped else (dependent, second)
            rows.append((start, end, self.on_chart(chart, endpoint, swapped)))
        return rows


def certified_minor(rows, columns, prime, accuracy):
    if not rows:
        return 0, [], [], 0
    modulus = prime**accuracy
    matrix = [[row[index] for index in columns] for row in rows]
    row_indices = list(range(len(rows)))
    column_indices = list(columns)
    rank = total = 0
    while rank < min(len(rows), len(columns)):
        candidates = [(valuation(matrix[i][j], prime), i, j)
                      for i in range(rank, len(rows)) for j in range(rank, len(columns))
                      if matrix[i][j]]
        if not candidates:
            break
        v, row, col = min(candidates)
        if total+v >= accuracy:
            break
        total += v
        matrix[rank], matrix[row] = matrix[row], matrix[rank]
        row_indices[rank], row_indices[row] = row_indices[row], row_indices[rank]
        for row_values in matrix:
            row_values[col], row_values[rank] = row_values[rank], row_values[col]
        column_indices[col], column_indices[rank] = column_indices[rank], column_indices[col]
        power = prime**v
        quotient_modulus = modulus//power
        inverse = pow(matrix[rank][rank]//power, -1, quotient_modulus)
        for i in range(rank+1, len(rows)):
            assert matrix[i][rank] % power == 0
            factor = (matrix[i][rank]//power)*inverse % quotient_modulus
            for j in range(rank, len(columns)):
                matrix[i][j] = (matrix[i][j]-factor*matrix[rank][j]) % modulus
            assert not matrix[i][rank]
        rank += 1
    selected_rows = row_indices[:rank]
    selected_columns = column_indices[:rank]
    det = int(fmpz_mat([[rows[i][j] for j in selected_columns] for i in selected_rows]).det())
    if rank:
        assert det % modulus and valuation(det, prime) == total
    return rank, selected_rows, selected_columns, total


def all_ratios():
    return [(a, b) for a in range(1, 61) for b in range(a+1, 61)
            if 60 % (a*b) == 0 and gcd(a,b) == 1]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, choices=(2, 3, 5))
    parser.add_argument("--accuracy", type=int, default=100)
    parser.add_argument("--ratio", choices=[f"{b}/{a}" for a,b in all_ratios()])
    args = parser.parse_args()
    primes = (2, 3, 5) if args.prime is None else (args.prime,)
    for prime in primes:
        calculation = DiscIntegrals(prime, args.accuracy)
        for a, b in all_ratios():
            if args.ratio is not None and args.ratio != f"{b}/{a}":
                continue
            records = calculation.grid_rows(a, b)
            rows = [row for _, _, row in records]
            output = {"ratio":f"{b}/{a}", "prime":prime, "digits":args.accuracy,
                      "row_count":len(rows)}
            for name, columns in (
                ("total", list(range(15))),
                ("invariant", [n for n, (i,j) in enumerate(DIFFERENTIALS) if (i+j)%2]),
                ("anti_invariant", [n for n, (i,j) in enumerate(DIFFERENTIALS) if not (i+j)%2]),
            ):
                rank, chosen_rows, chosen_columns, v = certified_minor(rows, columns, prime, args.accuracy)
                output[name] = {"rank":rank, "valuation":v,
                                "edges":[records[i][:2] for i in chosen_rows],
                                "differentials":[DIFFERENTIALS[i] for i in chosen_columns]}
            print(json.dumps(output), flush=True)


if __name__ == "__main__":
    main()
