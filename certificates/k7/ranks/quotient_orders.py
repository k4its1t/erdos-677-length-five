"""Exact quotient Jacobian orders from counts over six field extensions."""

from argparse import ArgumentParser
import json
from math import isqrt
from pathlib import Path
from subprocess import run

from flint import fq_default_ctx, nmod_mat, nmod_poly

from grid_logarithms import all_ratios


CRITICAL_SQUARES = [-619173642240000, 5276639821824, -8131898880, 823543]


def smooth(a, b, p):
    ratio = b*pow(a, -1, p) % p
    critical = nmod_poly(CRITICAL_SQUARES, p)
    shifted = nmod_poly([c*pow(ratio, 2*j, p) for j,c in enumerate(CRITICAL_SQUARES)], p)
    return critical.degree() == 3 and critical.gcd(shifted).degree() == 0


def prime_generator(p):
    return next(x for x in range(2, p) if len({pow(x,d,p) for d in range(p-1)}) == p-1)


def count(prime, degree, ratios, executable):
    if degree == 1:
        polynomial, generator = [0], prime_generator(prime)
    else:
        context = fq_default_ctx(prime, degree, "z")
        polynomial = [int(c) for c in context.modulus().coeffs()[:-1]]
        generator = 0
    inputs = [prime, degree, generator, *polynomial, *ratios]
    result = run([executable], input=" ".join(map(str, inputs)), capture_output=True,
                 text=True, check=True)
    return dict(tuple(map(int, line.split())) for line in result.stdout.splitlines())


def order_from_counts(prime, counts):
    sums = [prime**i + 1 - c for i,c in enumerate(counts, 1)]
    assert all(s*s <= 144*prime**i for i,s in enumerate(sums, 1))
    coefficients = [1]
    for i in range(1, 7):
        numerator = -sum(coefficients[i-j]*sums[j-1] for j in range(1,i+1))
        quotient, remainder = divmod(numerator, i)
        assert remainder == 0
        coefficients.append(quotient)
    full = coefficients + [coefficients[i]*prime**(6-i) for i in range(5,-1,-1)]
    return sum(full), full


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("primes", nargs="*", type=int, default=[11,13,17,19])
    parser.add_argument("--counter", default=str(Path(__file__).with_name("quotient_counts")))
    args = parser.parse_args()
    for prime in args.primes:
        assert prime >= 11 and not any(prime%d == 0 for d in range(2,isqrt(prime)+1))
        branches = [(a,b) for a,b in all_ratios() if smooth(a,b,prime)]
        ratios = sorted({b*pow(a,-1,prime)%prime for a,b in branches})
        if not ratios:
            continue
        counts = [count(prime, d, ratios, args.counter) for d in range(1,7)]
        for a,b in branches:
            ratio = b*pow(a,-1,prime)%prime
            sequence = [record[ratio] for record in counts]
            order, coefficients = order_from_counts(prime, sequence)
            print(json.dumps({"ratio":f"{b}/{a}", "prime":prime,
                              "quotient_counts":sequence, "coefficients":coefficients,
                              "order":order}), flush=True)


if __name__ == "__main__":
    main()
