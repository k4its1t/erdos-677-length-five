"""Rank certificates using a local log lattice and reductions at other primes."""

from argparse import ArgumentParser
from itertools import product
import json
from pathlib import Path

from flint import nmod_mat

from grid_logarithms import DIFFERENTIALS, ROOTS, DiscIntegrals, all_ratios, shift_factor, valuation
from quotient_jacobian import BASE_POINT, POINTS, POINT_INDEX, QuotientJacobian, canonical


def log_kernel(a, b, integrals):
    prime, accuracy = integrals.prime, integrals.accuracy
    modulus = integrals.modulus
    records = integrals.grid_rows(a, b)
    columns = [index for index, (i,j) in enumerate(DIFFERENTIALS) if (i+j) % 2]
    matrix = []
    vectors = []
    for first, second, row in records:
        swapped = first[0] != second[0]
        dependent = first[1] if swapped else first[0]
        coefficient = a if swapped else b
        distance = second[0]-first[0] if swapped else second[1]-first[1]
        scale = valuation(distance, prime)
        exponent, unit = shift_factor(coefficient, prime)
        derivative_level = sum(valuation(dependent-r, prime) for r in ROOTS if dependent != r)
        power = 10-integrals.loss+scale-derivative_level-exponent
        assert power >= 0
        multiplier = prime**power * pow(unit, -1, modulus)
        matrix.append([multiplier*row[j] % modulus for j in columns])
        vector = [0]*len(POINTS)
        vector[POINT_INDEX[canonical(first)]] -= 1
        vector[POINT_INDEX[canonical(second)]] += 1
        vectors.append(vector)
    pivots = []
    dimension = len(columns)
    for rank in range(dimension):
        v, i, j = min((valuation(matrix[i][j], prime), i, j)
                      for i in range(rank, len(matrix)) for j in range(rank, dimension)
                      if matrix[i][j])
        assert v < accuracy-1
        pivots.append(v)
        matrix[rank], matrix[i] = matrix[i], matrix[rank]
        vectors[rank], vectors[i] = vectors[i], vectors[rank]
        for row in matrix:
            row[rank], row[j] = row[j], row[rank]
        power = prime**v
        quotient = modulus//power
        inverse = pow(matrix[rank][rank]//power, -1, quotient)
        for i in range(rank+1, len(matrix)):
            assert matrix[i][rank] % power == 0
            factor = matrix[i][rank]//power * inverse % quotient
            for j in range(rank, dimension):
                matrix[i][j] = (matrix[i][j] - factor*matrix[rank][j]) % modulus
            vectors[i] = [(entry-factor*pivot) % prime
                          for entry,pivot in zip(vectors[i], vectors[rank])]
    assert all(not any(row) for row in matrix[dimension:])
    kernel = vectors[dimension:]
    assert all(sum(vector)%prime == 0 for vector in kernel)
    if not kernel:
        return [], pivots
    reduced, rank = nmod_mat(kernel, prime).rref()
    return [list(map(int,row)) for row in reduced.tolist()[:rank]], pivots


def residue_at_prime(a, b, prime, residue_prime, order, vectors):
    jacobian = QuotientJacobian(a,b,prime)
    scalars = [0]*len(POINTS)
    sites = [index for index,point in enumerate(POINTS)
             if point != BASE_POINT and any(vector[index] for vector in vectors)]
    representatives = []
    for index in sites:
        x = jacobian.multiple(jacobian.point_class(POINTS[index]), order//residue_prime)
        if jacobian.is_zero(x):
            continue
        if not representatives:
            assert jacobian.is_zero(jacobian.multiple(x, residue_prime))
            representatives = [jacobian.negate(jacobian.multiple(x,k)) for k in range(1,residue_prime)]
            scalars[index] = 1
            continue
        scalars[index] = next(k for k,y in enumerate(representatives,1)
                              if jacobian.is_zero(jacobian.add(x,y)))
    return [sum(c*v for c,v in zip(scalars,vector)) % residue_prime for vector in vectors]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--log-prime", type=int, choices=(2,3,5), default=2)
    parser.add_argument("--index", type=int, choices=range(22), action="append")
    parser.add_argument("--orders", nargs="+", default=["quotient-orders.jsonl","quotient-orders-p23.jsonl"])
    args = parser.parse_args()
    orders = {}
    for filename in args.orders:
        for line in Path(filename).read_text().splitlines():
            data = json.loads(line)
            orders.setdefault(data["ratio"], {})[data["prime"]] = data["order"]
    ell = args.log_prime
    integrals = DiscIntegrals(ell, 100)
    for index, (a,b) in enumerate(all_ratios()):
        if args.index and index not in args.index:
            continue
        ratio = f"{b}/{a}"
        vectors, pivots = log_kernel(a,b,integrals)
        prime_orders = orders[ratio]
        torsion_bound = min(valuation(n,ell) for n in prime_orders.values())
        witnesses = {p: residue_at_prime(a,b,p,ell,n,vectors)
                     for p,n in sorted(prime_orders.items()) if n % ell == 0 and vectors}
        finite_rank = nmod_mat(list(witnesses.values()),ell).rank() if witnesses else 0
        data = {"ratio":ratio, "log_prime":ell, "log_pivots":pivots,
                "kernel_rank":len(vectors), "witness_rows":witnesses, "finite_rank":finite_rank,
                "torsion_bound":torsion_bound,
                "invariant_rank_lower":6+max(0,finite_rank-torsion_bound)}
        print(json.dumps(data), flush=True)


if __name__ == "__main__":
    main()
