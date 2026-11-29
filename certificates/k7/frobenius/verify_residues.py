"""Verify the exact residue and Frobenius certificates for Erdős #677, k=7."""

from fractions import Fraction
from itertools import permutations, product
from math import gcd

from flint import fmpz_poly, nmod_poly
from sympy import Poly, isprime, primerange, resultant, symbols, ZZ


Z, T, U, W, X = symbols("z t u w x")
H = U**7 - 42*U**5 - 44*U**4 + 465*U**3 + 900*U**2
C = (42*Z**3*(Z+1)*U**3 + 44*Z**2*(Z**2+Z+1)*U**2
     - 465*Z*(Z**3+Z**2+Z+1)*U - 900*(Z**4+Z**3+Z**2+Z+1))
K = (42*W**3 + 44*(T+1)*W**2 - 465*T*(T+2)*W
     - 900*(T+2)*(T**2+T-1))
SEVENTH_TRACE = T**7 - 7*T**5 + 14*T**3 - 7*T


def branches():
    return [(a, b) for a in range(1, 61) for b in range(a+1, 61)
            if 60 % (a*b) == 0 and gcd(a, b) == 1]


def primitive_resultant(left, right, variable, remaining):
    value = Poly(resultant(left, right, variable), remaining, domain=ZZ)
    _, value = value.primitive()
    if value.LC() < 0:
        value = -value
    return fmpz_poly([int(coefficient) for coefficient in reversed(value.all_coeffs())])


def trace_polynomial(a, b):
    return primitive_resultant((a*b)**2*SEVENTH_TRACE-a**4-b**4, K, T, W)


def coordinate_polynomial(a, b):
    return primitive_resultant(a*a*Z**7-b*b, C.subs(U, X**2-4), Z, X)


def factor_degrees(polynomial):
    _, factors = polynomial.factor()
    return [factor.degree() for factor, exponent in factors for _ in range(exponent)]


def finite_field_degrees(polynomial):
    _, factors = polynomial.factor()
    if any(exponent != 1 for _, exponent in factors):
        return None
    return sorted(factor.degree() for factor, _ in factors)


def degrees_at_root(z, prime):
    cubic = nmod_poly([
        -900*(z**4+z**3+z**2+z+1),
        -465*z*(z**3+z**2+z+1),
        44*z**2*(z**2+z+1),
        42*z**3*(z+1),
    ], prime)
    if cubic.degree() != 3:
        return None
    return (finite_field_degrees(cubic),
            finite_field_degrees(cubic(nmod_poly([-4, 0, 1], prime))))


def fiber_degrees(a, b, prime):
    ratio_square = pow(b*pow(a, -1, prime), 2, prime)
    z = pow(ratio_square, pow(7, -1, prime-1), prime)
    return degrees_at_root(z, prime)


def affine_orbit(bits):
    for slope in range(1, 7):
        for translation in range(7):
            order = [(slope*i+translation) % 7 for i in range(7)]
            yield sum(bits[i] << j for j, i in enumerate(order)) + sum(
                bits[7+i] << (7+j) for j, i in enumerate(order))


def insert_binary_vector(vector, basis):
    while vector:
        pivot = vector.bit_length()-1
        if pivot not in basis:
            basis[pivot] = vector
            return
        vector ^= basis[pivot]


def abelian_witnesses(a, b, limit=50000):
    basis = {}
    witnesses = []
    for prime in map(int, primerange(11, limit)):
        if prime % 7 != 1:
            continue
        polynomial = nmod_poly([-b*b, 0, 0, 0, 0, 0, 0, a*a], prime)
        roots = sorted(int(root) for root, _ in polynomial.roots())
        if len(roots) != 7:
            continue
        z = roots[0]
        zeta = roots[1]*pow(z, -1, prime) % prime
        data = [degrees_at_root(z*pow(zeta, i, prime) % prime, prime) for i in range(7)]
        if any(pair is None or None in pair for pair in data):
            continue
        bits = [(3-len(cubic)) % 2 for cubic, _ in data] + [
                (6-len(sextic)) % 2 for _, sextic in data]
        old_rank = len(basis)
        for vector in affine_orbit(bits):
            insert_binary_vector(vector, basis)
        if len(basis) != old_rank:
            witnesses.append((prime, ''.join(map(str, bits)), len(basis)))
        if len(basis) == 14:
            return len(basis), witnesses
    return len(basis), witnesses


def group_witnesses(a, b, limit=10000):
    witnesses = {}
    for prime in map(int, primerange(11, limit)):
        if prime % 7 not in (2, 4):
            continue
        data = fiber_degrees(a, b, prime)
        if data is None:
            continue
        cubic, sextic = data
        if cubic == [3] and sextic == [6]:
            witnesses.setdefault("six_cycle", prime)
        if cubic == [1, 2] and sextic == [1, 1, 2, 2]:
            witnesses.setdefault("pair_transposition", prime)
        if cubic == [1, 1, 1] and sextic == [1, 1, 1, 1, 2]:
            witnesses.setdefault("single_sign_flip", prime)
        if len(witnesses) == 3:
            return witnesses
    raise AssertionError(f"Incomplete witnesses for b/a = {b}/{a}: {witnesses}")


def verify_identities():
    assert Poly(H.subs(U, Z*U) - Z**7*H - Z**2*(Z-1)*U**2*C, Z, U).is_zero
    cleared_trace = Z**3 * K.subs({T: Z+1/Z, W: (Z+1)*U})
    assert Poly(cleared_trace.expand() - (Z+1)**2*C, Z, U).is_zero
    trace_identity = SEVENTH_TRACE.subs(T, Z+1/Z) - Z**7 - Z**-7
    assert Poly((Z**7*trace_identity).expand(), Z).is_zero


def verify_common_forbidden_prime(a, b, coordinate):
    prime = 1559
    assert isprime(prime) and gcd(7, prime-1) == 1
    assert ((a*b)**2*(b*b-a*a)) % prime != 0
    cubic, sextic = fiber_degrees(a, b, prime)
    assert cubic is not None and sextic is not None and 1 not in sextic
    reduction = nmod_poly([int(c) % prime for c in coordinate.coeffs()], prime)
    assert reduction.degree() == 42
    assert reduction.gcd(reduction.derivative()).is_one()
    assert not reduction.roots()


def verify_density():
    stable_fibers = sum(
        any(permutation[i] == i and sign[i] == 0 for i in range(3))
        for permutation in permutations(range(3))
        for sign in product((0, 1), repeat=3)
    )
    assert stable_fibers == 19
    affine_fixed_points = [sum((slope*i+translation) % 7 == i for i in range(7))
                           for slope in range(1, 7) for translation in range(7)]
    assert len(affine_fixed_points) == 42
    assert [affine_fixed_points.count(i) for i in (0, 1, 7)] == [6, 35, 1]
    density = (35 * Fraction(19, 48) + 1 - Fraction(29, 48)**7) / 42
    assert density == Fraction(8703161124523, 24656870375424)
    return density


if __name__ == "__main__":
    verify_identities()
    pairs = branches()
    assert len(pairs) == 22
    for a, b in pairs:
        trace = trace_polynomial(a, b)
        coordinate = coordinate_polynomial(a, b)
        assert factor_degrees(trace) == [21]
        assert factor_degrees(coordinate) == [42]
        verify_common_forbidden_prime(a, b, coordinate)
        local = group_witnesses(a, b)
        rank, split = abelian_witnesses(a, b)
        assert rank == 14
        print(f"{b}/{a} {local} split={split}", flush=True)

    density = verify_density()
    print(f"Allowed-prime density: {density} = {float(density):.12f}")
    print("1559 is forbidden in all 22 branches.")
