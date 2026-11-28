"""Branch isolation and integer real period lattices for the genus-two models."""
from math import prod

from flint import arb_mat, fmpz_mat, fmpz_poly


def sextic(a, b):
    return [9*b*b, 16*a*b, 0, -50*a*b, 0, 16*a*b, 9*a*a]


def roots_of(coefficients):
    roots = [r for r, m in fmpz_poly(coefficients).complex_roots() if m == 1]
    assert len(roots) == 6
    roots.sort(key=lambda z: (round(float(z.real), 9), float(z.imag)))
    for left, right in zip(roots, roots[1:]):
        assert left.real < right.real or (
            left.conjugate().overlaps(right) and left.imag < 0 < right.imag
        )
    # Verify each nonreal root has exactly its matching conjugate.
    for root in roots:
        assert sum(root.conjugate().overlaps(other) for other in roots) == 1
    return roots


def paths_for_factors(roots, start, end):
    factors = []
    for root in roots:
        left, right = start-root, end-root
        assert abs(left) > 0 and abs(right) > 0
        direction = (left / abs(left) + right / abs(right)).conjugate()
        if (direction*left).real <= 0 or (direction*right).real <= 0:
            raise ArithmeticError("unable to isolate square-root branch")
        assert (direction*left).real > 0 and (direction*right).real > 0
        factors.append((root, direction))
    return factors


def root_product(factors, x, analytic):
    return prod(((x-root)*direction).sqrt(analytic=analytic) / direction.sqrt()
                for root, direction in factors)


def full_period_matrix(periods):
    return arb_mat([[p[i % 2].real if i < 2 else p[i % 2].imag for p in periods] for i in range(4)])


def real_period_coefficients(periods):
    matrix = full_period_matrix(periods)
    conj = arb_mat([[int(i == j)*(1 if i < 2 else -1) for j in range(4)] for i in range(4)])
    map_ball = matrix.inv()*conj*matrix
    integer_entries = []
    for i in range(4):
        for j in range(4):
            value = map_ball[i,j].unique_fmpz()
            assert value is not None
            integer_entries.append(value - int(i == j))
    integral = fmpz_mat(4,4,integer_entries).transpose()
    hermite, change = integral.hnf(transform=True)
    assert change*integral == hermite and abs(change.det()) == 1
    vectors = [tuple(change[i,j] for j in range(4)) for i in range(4)
               if all(hermite[i,j] == 0 for j in range(4))]
    assert len(vectors) == 2
    return vectors
