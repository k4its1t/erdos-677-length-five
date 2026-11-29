"""Exact completion of the four length-six cubic integral-point searches.

Requires python-flint (real balls, rational arithmetic, LLL) and SymPy
(polynomial identities). The full rational group bases are certified by
the accompanying Magma script. The proof note gives the initial David
bound and the inequalities turning the checks below into a finite search.
"""

from dataclasses import dataclass
from itertools import combinations
from math import gcd, isqrt, lcm, prod
import json

from flint import acb, arb, ctx, fmpq, fmpq_mat, fmpz_mat, fmpz_poly
import sympy as sp


@dataclass(frozen=True)
class Case:
    a: int
    b: int
    coeffs: tuple
    scale: int
    shift: int
    basis: tuple
    basis_change: tuple

    @property
    def ratio(self):
        return fmpq(self.b, self.a)

    @property
    def chart(self):
        t = self.ratio
        return -768 * t * (t - 1) * (t + 1), 1 + 32 / (1 + t), 1 + 32 * t / (1 + t)


CASES = (
    Case(1, 2, (-1, -65, 261), 2, 4, ((-7, -18), (13, 38), (5, 6)),
         ((0, 0, 1), (0, 1, 1), (1, 0, 0))),
    Case(2, 5, (1, -1633, 32963), 1, 22, ((-1, -186), (23, 90), (158, 1935)),
         ((0, 1, 0), (1, -1, 0), (-1, 0, 1))),
    Case(1, 5, (-1, -408, 6912), 2, 192, ((-24, -48), ("-276/25", "12468/125"), (-18, -90)),
         ((0, 1, -2), (0, 0, 1), (1, 1, -2))),
    Case(1, 10, (1, -1633, 97763), 2, 988, (("221/4", "3387/8"), (14, 279), (383, -7470)),
         ((-1, 0, 1), (1, 1, -1), (-1, 0, 2))),
)

HEIGHT_ERROR = 30
TAIL_LOG_CONSTANT = 120
CENTRAL_HEIGHT_BOUND = 35 + HEIGHT_ERROR
INITIAL_MAX = 10**200


def h_poly(u):
    return (u - 1) * (u - 9) * (u - 25)


def ec_poly(case, x):
    p, q, r = case.coeffs
    return ((x + p) * x + q) * x + r


def point_add(case, first, second):
    if first is None:
        return second
    if second is None:
        return first
    x, y = first
    u, v = second
    p, q, _ = case.coeffs
    if x == u:
        if y == -v:
            return None
        slope = ((3 * x + 2 * p) * x + q) / (2 * y)
    else:
        slope = (v - y) / (u - x)
    out_x = slope**2 - p - x - u
    return out_x, slope * (x - out_x) - y


def inverse_chart(case, point):
    if point is None:
        return fmpq(1), fmpq(1)
    x, y = point
    t = case.ratio
    c, u0, v0 = case.chart
    z = 64 * (case.scale**2 * x + case.shift) / c
    w = 512 * case.scale**3 * y / c
    a_z = (1 + t * z)**3 - t * z**3
    b_z = (3 * v0 - 35) * (1 + t * z)**2 - t * (3 * u0 - 35) * z**2
    line = (w - b_z) / (2 * a_z)
    return u0 + z * line, v0 + (1 + t * z) * line


def symbolic_checks(case):
    def rational(value):
        return sp.Rational(str(value))

    z, line, u, v = sp.symbols("z line u v")
    t = rational(case.ratio)
    c, u0, v0 = map(rational, case.chart)
    x_model = (c * z / 64 - case.shift) / case.scale**2
    jac = sp.Poly(h_poly(v0 + (1 + t*z) * line) - t*h_poly(u0 + z * line), line)
    assert jac.nth(0) == 0
    a_z, b_z, c_z = (jac.nth(e) for e in (3, 2, 1))
    assert sp.expand(a_z - ((1 + t*z)**3 - t*z**3)) == 0
    assert sp.expand(b_z - ((3*v0-35)*(1+t*z)**2-t*(3*u0-35)*z**2)) == 0
    delta = sp.expand(b_z**2 - 4*a_z*c_z)
    assert sp.expand(delta * (c / (512 * case.scale**3))**2 - ec_poly(case, x_model)) == 0
    assert sp.expand(h_poly(t * (u - 1) + 1) - t*h_poly(u)
                     - t*(t-1)*(u-1)**2*((t+1)*(u-1)-32)) == 0
    assert u0.q != 1
    assert gcd(case.a, case.b) == 1
    assert any(k**3 < case.b < (k+1)**3 for k in range(1,3))

    # Bound the height of x on a point with integral original coordinates.
    denominator = case.a * (v - 1) - case.b * (u - 1)
    affine = 64 * (case.a + case.b) * denominator
    numerator = case.a * c * ((case.a + case.b) * u - (case.a + case.b) * u0) - case.shift*affine
    affine = case.scale**2 * affine
    for form in (numerator, affine):
        terms = sp.Poly(form, u, v)
        assert all(x.is_Integer for x in terms.coeffs())
        assert sum(abs(value)*4**exp[1] for exp, value in terms.terms()) < 10**10

    # Bounds for the curve and x-coordinate heights in David's theorem.
    p, q, r = case.coeffs
    short_a = q - sp.Rational(p*p, 3)
    short_b = r - sp.Rational(p*q, 3) + sp.Rational(2*p**3, 27)
    g2, g3 = -short_a/4, -short_b/16
    j = 1728*g2**3 / (g2**3 - 27*g3**2)
    invariants = [sp.Rational(1), g2, g3, j]
    den = lcm(*(int(value.q) for value in invariants))
    assert max(abs(den * value) for value in invariants) < 2**100
    # x_infty = [a*c-64*shift*(a*alpha-b)]/[64*scale^2*(a*alpha-b)].
    assert abs(case.a*c+64*case.shift*case.b)+64*abs(case.shift)*case.a < 2**40
    assert 64*case.scale**2*(case.a+case.b) < 2**40
    assert sp.discriminant(ec_poly(case, z), z) < 0


def check_height_error(case):
    x = sp.Symbol("x")
    p, q, r = case.coeffs
    f = x**4 - 2*q*x*x - 8*r*x + q*q - 4*p*r
    g = 4 * ec_poly(case, x)
    witnesses = []
    for left, right in ((f, g), (sp.expand(x**4*f.subs(x, 1/x)), sp.expand(x**4*g.subs(x, 1/x)))):
        s, t, d = sp.gcdex(left, right, x)
        assert d == 1 and sp.expand(s*left+t*right) == 1
        terms = sp.Poly(s, x).coeffs() + sp.Poly(t, x).coeffs()
        assert max(sp.degree(s, x), sp.degree(t, x)) <= 3
        witnesses.append(terms)
    den = lcm(*(int(value.q) for terms in witnesses for value in terms))
    coefs = max(sum(abs(den*value) for value in terms) for terms in witnesses)
    upper = max(sum(abs(c) for c in sp.Poly(form, x).coeffs()) for form in (f, g))
    # max(|| Bezout ||_1, || F ||_1, || G ||_1) < exp(6*HEIGHT_ERROR).
    assert max(coefs, upper) < 2**(8*HEIGHT_ERROR)
    return int(coefs).bit_length(), int(upper).bit_length()


def canonical_height(case, point):
    if point is None:
        return arb(0)
    power = 4**7
    for _ in range(7):
        point = point_add(case, point, point)
    x, _ = point
    h_x = arb(max(abs(x.numerator), x.denominator)).log()
    return h_x/(2*power) + arb(0, fmpq(HEIGHT_ERROR, power))


def lower_height(case, basis):
    diags = [canonical_height(case, p) for p in basis]
    gram = [[diags[i] if i == j else None for j in range(3)] for i in range(3)]
    for i, j in combinations(range(3), 2):
        gram[i][j] = gram[j][i] = (canonical_height(case, point_add(case, basis[i], basis[j])) - diags[i] - diags[j])/2
    for n in range(200, 0, -1):
        lower = fmpq(n, 200)
        a, b, c = (gram[i][i] - arb(lower) for i in range(3))
        d, e, f = gram[0][1], gram[0][2], gram[1][2]
        if a > 0 and a*b-d*d > 0 and a*b*c + 2*d*e*f - a*f*f - b*e*e - c*d*d > 0:
            return lower, gram
    raise ArithmeticError("height matrix lower bound failed")


def infinity_point(case):
    t = arb(case.ratio)
    c, u0, v0 = map(arb, case.chart)
    alpha = t.root(3)
    slope = alpha-t
    x = (c/(64*slope) - case.shift) / case.scale**2
    y = c * ((35-3*v0)*alpha**2 - t*(35-3*u0)) / (512*case.scale**3*slope**2)
    assert abs(y) > 2
    assert ec_poly(case, x+arb(0,"1e-12")) > 1
    assert (ec_poly(case, x)-y*y).contains(0)
    return x, y


def normalized_logs(case, points):
    p, q, r = case.coeffs
    roots = fmpz_poly([r,q,p,1]).complex_roots()
    real_roots = [value.real for value, mult in roots if value.imag.contains(0) and mult == 1]
    assert len(real_roots) == 1
    root, = real_roots
    c = (3*root + 2*p)*root + q
    m = (1 - (3*root+p)/(2*c.sqrt()))/2
    assert 0 < m < 1
    k = acb(m).elliptic_k().real
    omega = 4*k/c.root(4)
    assert arb("0.01") < omega < 10
    assert 2*arb.pi()*k/acb(1-m).elliptic_k().real < 1000
    values = []
    for x, y in points:
        fraction = (arb(x)-root).sqrt()/c.root(4)
        if fraction > 1:
            angle = 2*(1/fraction).atan()
            phi = acb.elliptic_f(acb(angle), acb(m)).real/(4*k)
        elif fraction < 1:
            angle = 2*fraction.atan()
            phi = arb(1)/2 - acb.elliptic_f(acb(angle), acb(m)).real/(4*k)
        else:
            raise ArithmeticError("amplitude not isolated")
        assert phi > 0
        if arb(y) < 0:
            phi = 1 - phi
        else:
            assert arb(y) > 0
        assert phi < 1
        values.append(phi)
    return omega, values


def nearest(value):
    return int((value + arb(1)/2).floor().unique_fmpz())


def lattice_distance_squared(values, scale):
    row_1, row_2, row_3, target = (nearest(scale*value) for value in values)
    source = fmpz_mat([[1,0,0,row_1], [0,1,0,row_2], [0,0,1,row_3], [0,0,0,scale]])
    basis, change = source.lll(transform=True)
    assert change*source == basis and abs(change.det()) == 1
    dual = fmpq_mat(basis).inv()
    distances = []
    for i in range(4):
        coord = target * dual[3, i]
        remainder = coord - (coord + fmpq(1,2)).floor()
        distances.append(remainder**2 / sum(dual[j,i]**2 for j in range(4)))
    return max(distances)


def reduce_coefficients(values, height_lower):
    max_coeff = INITIAL_MAX
    norm_bound = 3*max_coeff**2
    audit = []
    for _ in range(12):
        old_max = max_coeff
        scale = (10*(max_coeff+1))**4
        for _ in range(8):
            d2 = lattice_distance_squared(values, scale) - 3*max_coeff**2
            if d2 > 0:
                lower = isqrt(int(d2.floor())) - (2*max_coeff+1)
                if lower > 0:
                    break
            scale *= 10
        else:
            raise ArithmeticError("unable to certify positive lattice separation")
        new_bound = (TAIL_LOG_CONSTANT + arb(scale).log() - arb(lower).log()) / arb(2*height_lower)
        norm_bound = min(norm_bound, int(new_bound.upper().floor().unique_fmpz()))
        max_coeff = min(max_coeff, isqrt(norm_bound))
        audit.append({"scale": str(scale), "lower": str(lower), "norm_bound": str(norm_bound)})
        if max_coeff >= old_max:
            break
    central_bound = int((fmpq(CENTRAL_HEIGHT_BOUND)/height_lower).floor())
    return max(norm_bound, central_bound), audit


def finitely_many_points(case, basis, norm_bound):
    maximum = isqrt(norm_bound)
    multiples = []
    for point in basis:
        positive = [None, point]
        for _ in range(2, maximum+1):
            positive.append(point_add(case, positive[-1], point))
        both = [(x,-y) for x,y in reversed(positive[1:])] + positive
        multiples.append(both)
    found = {(1,1)}
    checked = 0
    for a in range(-maximum, maximum+1):
        max_b = isqrt(norm_bound-a*a)
        for b in range(-max_b, max_b+1):
            pair = point_add(case, multiples[0][a+maximum], multiples[1][b+maximum])
            max_c = isqrt(norm_bound-a*a-b*b)
            for c in range(-max_c, max_c+1):
                point = point_add(case, pair, multiples[2][c+maximum])
                checked += 1
                u, v = inverse_chart(case, point)
                if u.denominator == v.denominator == 1:
                    u, v = int(u.numerator), int(v.numerator)
                    assert case.a*h_poly(v) == case.b*h_poly(u)
                    found.add((u,v))
    return sorted(found), checked


def compatible_starts(case, points):
    pairs = []
    for u, v in points:
        if min(u, v) < 49:
            continue
        s, t = isqrt(u), isqrt(v)
        if s*s != u or t*t != v or s % 2 == 0 or t % 2 == 0 or s >= t:
            continue
        n, m = (s-7)//2, (t-7)//2
        earlier = range(n+1, n+7)
        later = range(m+1, m+7)
        first_lcm, second_lcm = lcm(*earlier), lcm(*later)
        assert case.a*prod(later) == case.b*prod(earlier)
        if first_lcm == second_lcm:
            pairs.append((n, m, first_lcm))
    return pairs


def main():
    # This precision also covers any retry of the first lattice scale.
    ctx.prec = 3800
    assert 3*10**36 * 4**50 * 6**108 * 3**12 * 1000**5 < 10**200
    records = []
    for case in CASES:
        symbolic_checks(case)
        bezout_bits = check_height_error(case)
        original = [tuple(fmpq(coord) for coord in point) for point in case.basis]
        assert all(y*y == ec_poly(case,x) for x,y in original)
        assert abs(fmpz_mat(case.basis_change).det()) == 1
        basis = []
        for row in case.basis_change:
            result = None
            for coefficient, (x,y) in zip(row, original):
                for _ in range(abs(coefficient)):
                    result = point_add(case,result,(x,y) if coefficient > 0 else (x,-y))
            basis.append(result)
        for x,y in basis:
            assert y*y == ec_poly(case,x)
            assert 2 * arb(max(abs(x.numerator), x.denominator)).log() < 40
        lower, gram = lower_height(case,basis)
        print(f"ratio {case.b}/{case.a}: certified height > {lower} * squared norm", flush=True)
        omega, logs = normalized_logs(case, basis+[infinity_point(case)])
        bound, reductions = reduce_coefficients(logs,lower)
        print(f"ratio {case.b}/{case.a}: squared coefficient norm <= {bound}", flush=True)
        points, checked = finitely_many_points(case,basis,bound)
        print(f"checked {checked} group coefficients, {len(points)} integral points: {points}", flush=True)
        pairs = compatible_starts(case, points)
        records.append({"ratio": f"{case.b}/{case.a}", "height_lower": str(lower),
                        "height_bits": bezout_bits, "period": omega.str(14),
                        "basis": [[str(x),str(y)] for x,y in basis],
                        "heights": [[value.str(8) for value in row] for row in gram],
                        "reductions": reductions, "norm_bound": bound,
                        "coefficients_checked": checked, "points": points,
                        "equal_lcm_starts": pairs})
    overlaps = sorted(pair for record in records for pair in record["equal_lcm_starts"])
    assert overlaps == [(3,4,2520), (5,6,27720), (13,15,1627920)]
    assert all(m-n < 6 for n,m,_ in overlaps)
    print(json.dumps(records, indent=2))


if __name__ == "__main__":
    main()
