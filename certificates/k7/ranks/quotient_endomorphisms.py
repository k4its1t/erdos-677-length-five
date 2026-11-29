"""Certify Picard number one for quotient Jacobians when reductions suffice."""

from argparse import ArgumentParser
from collections import defaultdict
import json
from math import gcd, isqrt, lcm
from pathlib import Path

from flint import fmpz_poly, nmod_mat, nmod_poly

from quotient_order_short import real_polynomial_top


TEST_PRIMES = (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)


def power_exponent(degree):
    maximum = degree*(degree-1)
    bound = 2*maximum**2
    phi = list(range(bound+1))
    for p in range(2,bound+1):
        if phi[p] == p:
            for n in range(p,bound+1,p):
                phi[n] -= phi[n]//p
    return lcm(*(n for n in range(1,bound+1) if phi[n] <= maximum))


def distinct_power_test(polynomial, exponent):
    for p in TEST_PRIMES:
        f = nmod_poly(polynomial.coeffs(),p)
        if not f[0] or f.gcd(f.derivative()).degree() != 0:
            continue
        n = f.degree()
        t = nmod_poly([0,1],p)
        row = t.pow_mod(exponent,f)
        rows = []
        for _ in range(n):
            rows.append([int(row[i]) for i in range(n)])
            row = (row*t) % f
        h = nmod_mat(rows,p).charpoly()
        if h.gcd(h.derivative()).degree() == 0:
            return p
    return None


def primitive_test(h):
    for p in TEST_PRIMES:
        f = nmod_poly(h.coeffs(),p)
        _, factors = f.factor()
        if sorted((g.degree(),e) for g,e in factors) == [(1,1),(5,1)]:
            return p
    return None


def frobenius_polynomials(record):
    q = record["prime"]
    if "coefficients" in record:
        polynomial = fmpz_poly(record["coefficients"][::-1])
        counts = record["quotient_counts"]
    else:
        counts = record["counts"]
        polynomial = None
    real = real_polynomial_top(q,counts[:5])
    real[0] = record["order"] - real(q+1)
    if polynomial is None:
        z = fmpz_poly([0,1])
        linear = z*z+q
        polynomial = sum((real[j]*z**(6-j)*linear**j for j in range(7)), fmpz_poly())
    assert polynomial.degree() == 12 and polynomial(1) == record["order"]
    return polynomial, real


def compare_fields(first,second):
    d1,d2 = first["discriminant"],second["discriminant"]
    common = gcd(d1,d2)
    return any(isqrt(x)**2 != x for x in (d1//common,d2//common))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("orders", nargs="+")
    args = parser.parse_args()
    ratios = defaultdict(list)
    exponent = power_exponent(12)
    for filename in args.orders:
        for line in Path(filename).read_text().splitlines():
            record = json.loads(line)
            p = record["prime"]
            f,h = frobenius_polynomials(record)
            if not f[6] % p:
                continue
            _, factors = f.factor()
            if len(factors) != 1 or factors[0][1] != 1:
                continue
            witness = distinct_power_test(f,exponent)
            if witness is None:
                continue
            cm_norm = int(h.resultant(fmpz_poly([-4*p,0,1])))
            ratios[record["ratio"]].append({"prime":p, "absolute_test_prime":witness,
                         "primitive_prime":primitive_test(h), "discriminant":int(h.discriminant()),
                         "cm_norm":cm_norm,
                         "real_polynomial":list(map(int,h.coeffs()))})
    for ratio, records in sorted(ratios.items()):
        pair = next(([d,e] for d in records if d["primitive_prime"] is not None
                     for e in records if compare_fields(d,e)),None)
        no_quadratic = pair is not None and any(isqrt(d["cm_norm"])**2 != d["cm_norm"] for d in pair)
        print(json.dumps({"ratio":ratio, "picard_one":pair is not None,
                          "endomorphism_ring_Z":no_quadratic,
                          "witnesses":pair if pair is not None else records}), flush=True)


if __name__ == "__main__":
    main()
