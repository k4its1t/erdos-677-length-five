"""An auxiliary polynomial on the complement of four cells at length seven."""

from argparse import ArgumentParser
from functools import reduce
import json
from math import gcd, lcm

from flint import ctx, fmpq, fmpq_series, fmpz, fmpz_mat, fmpz_poly


P = fmpz_poly([0, -36, 0, 49, 0, -14, 0, 1])


def integer_vector(numbers):
    denominator = lcm(*(int(coefficient.denominator) for coefficient in numbers))
    values = [int(coefficient * denominator) for coefficient in numbers]
    content = reduce(gcd, values, 0)
    return [coefficient // content for coefficient in values] if content else values


def inverse_at(root, precision, scale):
    polynomial = P(fmpz_poly([root, 1]))
    inverse = fmpq_series(polynomial.coeffs(), prec=precision).reversion()
    return root + fmpq_series([inverse[k]*scale**k for k in range(precision)],
                              prec=precision)


def grouped_quotient(precision, scale):
    lower = inverse_at(-2, precision, scale)
    upper = inverse_at(2, precision, scale)
    summation, product = lower + upper, lower * upper
    empty = fmpq_series([], prec=precision)
    quotient = [empty for _ in range(7)]
    quotient[5] = fmpq_series([1], prec=precision)
    for power in range(4, -1, -1):
        quotient[power] = P[power+2] + summation*quotient[power+1] - product*quotient[power+2]
    assert (product*quotient[0]).coeffs() == [0, -scale]
    assert (product*quotient[1] - summation*quotient[0]).coeffs() == [-36]
    return quotient[:6]


def smallest_solution(rows):
    matrix = fmpz_mat(rows)
    kernel, dimension = matrix.nullspace()
    if not dimension:
        raise ArithmeticError("no nonzero auxiliary polynomial at this degree")
    basis = [integer_vector([fmpq(kernel[i,j]) for i in range(kernel.nrows())])
             for j in range(dimension)]
    return min(basis, key=lambda vector: max(map(abs, vector)))


def auxiliary(ratio, precision, max_degree):
    ctx.cap = precision
    ea = grouped_quotient(precision, fmpq(1))
    eb = grouped_quotient(precision, ratio)
    products = [[s*t for t in eb] for s in ea]
    basis = [(r,u,v) for r in range(precision) for u in range(2) for v in range(2)
             if (r+u+v-max_degree) % 2 == 0]
    large_terms = [(p,i,j) for p in range(precision) for i in range(7) for j in range(7)
                   if (p+i+j-max_degree) % 2 == 0 and 7*p+i+j > max_degree]
    rows = []
    for p,i,j in large_terms:
        entries = [products[i-u][j-v][p-r]
                   if p>=r and 0<=i-u<6 and 0<=j-v<6 else fmpq(0)
                   for r,u,v in basis]
        rows.append(integer_vector(entries))
    solution = smallest_solution(rows)
    multipliers = [[fmpq_series([0]*precision, prec=precision) for _ in range(2)]
                   for _ in range(2)]
    for (p,u,v),br in zip(basis,solution):
        multipliers[u][v][p] = br
    terms = []
    for i in range(7):
        for j in range(7):
            total = sum((multipliers[u][v]*products[i-u][j-v]
                         for u in range(2) for v in range(2)
                         if 0<=i-u<6 and 0<=j-v<6),
                        fmpq_series([], prec=precision))
            for p, coefficient in enumerate(total.coeffs()):
                if coefficient:
                    assert 7*p+i+j <= max_degree
                    terms.append((p,i,j,coefficient))
    raw_coefficients = integer_vector([entry[-1] for entry in terms])
    cached_powers = [P**power for power in range(precision)]
    polynomials = [fmpz_poly([]) for _ in range(7)]
    for (power, i, j, _), coefficient in zip(terms,raw_coefficients):
        polynomials[j] += coefficient * cached_powers[power].left_shift(i)
    return {(i,j): coefficient for j,polynomial in enumerate(polynomials)
            for i,coefficient in enumerate(polynomial.coeffs()) if coefficient}


def lower_leading(a, b, coefficients, degree):
    bits = 64
    leading = [(j,c) for (i,j),c in coefficients.items() if i+j==degree]
    while True:
        denominator = fmpz(1)<<bits
        radicand = b*denominator**7
        lower = (radicand//a).root(7)
        assert a*lower**7 < radicand < a*(lower+1)**7
        lo, hi = fmpq(0), fmpq(0)
        for j,c in leading:
            values = [fmpq(c*v**j, denominator**j) for v in (lower,lower+1)]
            lo += min(values)
            hi += max(values)
        if lo > 0:
            return lo
        if hi < 0:
            return -hi
        bits *= 2


def certificate(a, b, precision, max_degree, exponent):
    coefficients = auxiliary(fmpq(b,a), precision, max_degree)
    degree = max(i+j for i,j in coefficients)
    maximum = max(map(abs,coefficients.values()))
    count = len(coefficients)
    leading = lower_leading(a,b,coefficients,degree)
    zero = fmpq((64*count+2304)*maximum)/leading
    zero_cut = 2*(zero.numerator//zero.denominator+1)
    arithmetic = fmpz(a*720)**(2*precision)*count*maximum*1440**precision
    assert fmpq(7*precision-degree) - exponent*precision >= fmpq(1,2)
    bound = max(arithmetic**2, zero_cut, fmpz(16))
    return {"ratio":f"{b}/{a}", "degree":degree, "terms":count,
            "coefficient_bits":maximum.bit_length(), "cutoff_bits":bound.bit_length()}


def main():
    parser = ArgumentParser()
    parser.add_argument("--ratio")
    args = parser.parse_args()
    for a in range(1,61):
        for b in range(a+1,61):
            code = f"{b}/{a}"
            if 60%(a*b)==0 and gcd(a,b)==1 and args.ratio in (None,code):
                print(json.dumps(certificate(a,b,150,967,fmpq(11,20))),flush=True)


if __name__ == "__main__":
    main()
