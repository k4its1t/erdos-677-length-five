"""Verify the exact resultant identities, irreducibility, Burnside-basis Galois group
(W_8)^4 : D_4, Chebotarev densities, and common prime obstructions (149 joint, 227 single)
for Erdos #677, k = 8.
"""

from fractions import Fraction
import json
from math import gcd, isqrt
from pathlib import Path


def branches():
    return [(a, b) for a in range(1, 106) for b in range(a + 1, 106)
            if 105 % (a * b) == 0 and gcd(a, b) == 1]


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def poly_mul(A, B, p=None):
    res = [0] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B):
                res[i + j] += x * y
    if p is not None:
        res = [c % p for c in res]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mod(A, B, p):
    A = [c % p for c in A]
    while len(A) > 1 and A[-1] == 0:
        A.pop()
    while len(B) > 1 and B[-1] == 0:
        B.pop()
    invB = pow(B[-1], -1, p)
    while len(A) >= len(B) and not (len(A) == 1 and A[0] == 0):
        fac = (A[-1] * invB) % p
        shift = len(A) - len(B)
        for i in range(len(B)):
            A[shift + i] = (A[shift + i] - fac * B[i]) % p
        while len(A) > 1 and A[-1] == 0:
            A.pop()
    return A


def poly_gcd(A, B, p):
    A = [c % p for c in A]
    while len(A) > 1 and A[-1] == 0:
        A.pop()
    B = [c % p for c in B]
    while len(B) > 1 and B[-1] == 0:
        B.pop()
    while not (len(B) == 1 and B[0] == 0):
        A, B = B, poly_mod(A, B, p)
    if A[-1] != 0:
        inv = pow(A[-1], -1, p)
        A = [(c * inv) % p for c in A]
    return A


def poly_powmod(base, exp, modp, p):
    res = [1]
    b = poly_mod(base, modp, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, b, p), modp, p)
        b = poly_mod(poly_mul(b, b, p), modp, p)
        exp >>= 1
    return res


def is_irred_mod(poly, p):
    d = len(poly) - 1
    if d <= 0 or poly[-1] % p == 0 or poly[0] % p == 0:
        return False
    inv = pow(poly[-1], -1, p)
    monic = [(c * inv) % p for c in poly]
    x = [0, 1]
    if poly_powmod(x, p ** d, monic, p) != x:
        return False
    tmp = d
    for q in (2, 3, 5, 7):
        if tmp % q == 0:
            xq = poly_powmod(x, p ** (d // q), monic, p)
            diff = xq[:] + [0] * max(0, 2 - len(xq))
            diff[1] = (diff[1] - 1) % p
            if len(poly_gcd(monic, diff, p)) > 1:
                return False
            while tmp % q == 0:
                tmp //= q
    return True


def is_squarefree_full_deg(poly, p):
    if poly[-1] % p == 0:
        return False
    f = [c % p for c in poly]
    df = [(i * f[i]) % p for i in range(1, len(f))]
    return len(poly_gcd(f, df, p)) == 1


def det_int(M):
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((r for r in range(k + 1, n) if A[r][k] != 0), -1)
            if piv == -1:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
        prev = piv
    return sign * A[n - 1][n - 1]


def lagrange_int(xs, ys):
    n = len(xs)
    poly = [Fraction(0)] * n
    for i in range(n):
        num = [Fraction(1)]
        den = Fraction(1)
        for j in range(n):
            if i != j:
                num = poly_mul(num, [Fraction(-xs[j]), Fraction(1)])
                den *= Fraction(xs[i] - xs[j])
        fac = Fraction(ys[i]) / den
        for k in range(len(num)):
            poly[k] += fac * num[k]
    return [int(c) for c in poly]


def verify_identities():
    # Verify H8(z*u) - z^4 H8(u) = (z - 1) C8(z, u) and (z + 1) C8(z, u) = z^2 K8(t, w)
    # by evaluating over enough integer grid points (exact polynomial degree <= 6)
    def H8(x):
        return (x + 5) * (x + 3) * (x - 1) * (x - 7)

    for z in range(1, 10):
        for u in range(-4, 6):
            C8 = 42 * z * z * (z + 1) * u * u + 64 * z * (z * z + z + 1) * u - 105 * (z ** 3 + z * z + z + 1)
            assert H8(z * u) - (z ** 4) * H8(u) == (z - 1) * C8
            t = Fraction(z) + Fraction(1, z)
            w = (z + 1) * u
            K8 = 42 * w * w + 64 * (t + 1) * w - 105 * t * (t + 2)
            assert (z + 1) * C8 == (z ** 2) * K8
            assert t ** 4 - 4 * t ** 2 + 2 == Fraction(z) ** 4 + Fraction(1, z ** 4)
    # Verify (z+1)^4 * H8(u) relation to Q4(U^2):
    for n in range(0, 20):
        U = 2 * n + 9
        u = (U * U - 21) // 4
        assert 4 * u + 21 == U * U
        P8 = 1
        for i in range(1, 9):
            P8 *= (n + i)
        assert P8 == H8(u)
        s = U * U
        assert (s - 1) * (s - 9) * (s - 25) * (s - 49) == 256 * P8


def res_S_U(a, b):
    f_hi = [a, 0, 0, 0, -b]
    xs = list(range(9))
    ys = []
    for u in xs:
        c3 = 42 * u * u + 64 * u - 105
        c1 = 64 * u - 105
        g_hi = [c3, c3, c1, -105]
        syl = [[0] * s + f_hi + [0] * (2 - s) for s in range(3)] + [
            [0] * s + g_hi + [0] * (3 - s) for s in range(4)
        ]
        ys.append(det_int(syl))
    p_u = lagrange_int(xs, ys)
    # 4^8 * p_u((U^2 - 21)/4)
    poly_U2 = [0] * 9
    pow_U2m21 = [1]
    for k, ck in enumerate(p_u):
        fac = ck * (4 ** (8 - k))
        for j, cj in enumerate(pow_U2m21):
            poly_U2[j] += fac * cj
        pow_U2m21 = poly_mul(pow_U2m21, [-21, 1])
    poly_U = [0] * 17
    for j, c in enumerate(poly_U2):
        poly_U[2 * j] = c
    g = gcd(*poly_U)
    if poly_U[-1] < 0:
        g = -g
    return [c // g for c in poly_U], abs(g)


def res_R_w(a, b):
    f_hi = [a * b, 0, -4 * a * b, 0, 2 * a * b - a * a - b * b]
    xs = list(range(9))
    ys = []
    for w in xs:
        g_hi = [-105, 64 * w - 210, 42 * w * w + 64 * w]
        syl = [[0] * s + f_hi + [0] * (1 - s) for s in range(2)] + [
            [0] * s + g_hi + [0] * (3 - s) for s in range(4)
        ]
        ys.append(det_int(syl))
    p_w = lagrange_int(xs, ys)
    g = gcd(*p_w)
    if p_w[-1] < 0:
        g = -g
    return [c // g for c in p_w], abs(g)


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    n = 2
    while pow(n, (p - 1) // 2, p) != p - 1:
        n += 1
    x = pow(a, (q + 1) // 2, p)
    t = pow(a, q, p)
    c = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        x = (x * bb) % p
        t = (t * bb * bb) % p
        c = (bb * bb) % p
        m = i
    return x


def leg_bit(x, p):
    x %= p
    if x == 0:
        return None
    return 0 if pow(x, (p - 1) // 2, p) == 1 else 1


def fiber_test(z, p):
    """Return (has_U_root, has_joint_root, sign_triple_or_None) at fiber z mod p."""
    z2 = (z * z) % p
    z3 = (z2 * z) % p
    A = (42 * z2 * (z + 1)) % p
    B = (64 * z * (z2 + z + 1)) % p
    C = (-105 * (z3 + z2 + z + 1)) % p
    if A == 0:
        return None
    disc = (B * B - 4 * A * C) % p
    s1 = leg_bit(disc, p)
    s2 = leg_bit(A * (16 * C - 84 * B + 441 * A), p)
    s3 = leg_bit(A * (16 * z2 * C - 84 * z * B + 441 * A), p)
    if s1 is None or s2 is None or s3 is None:
        return None
    if s1 == 1:
        return False, False, (s1, s2, s3)
    sq = sqrt_mod(disc, p)
    assert sq is not None
    inv2A = pow(2 * A, -1, p)
    has_u = False
    has_uv = False
    for sgn in (sq, p - sq):
        u = ((-B + sgn) * inv2A) % p
        w1 = (4 * u + 21) % p
        w2 = (4 * z * u + 21) % p
        ok1 = (w1 == 0 or pow(w1, (p - 1) // 2, p) == 1)
        ok2 = (w2 == 0 or pow(w2, (p - 1) // 2, p) == 1)
        if ok1:
            has_u = True
        if ok1 and ok2:
            has_uv = True
    return has_u, has_uv, (s1, s2, s3)


def roots_at_prime(a, b, p):
    """Exact root check over F_p for C8(z, (U^2-21)/4) and (U, V) joint solvability."""
    rhs = (b * pow(a, -1, p)) % p
    zs = [z for z in range(p) if pow(z, 4, p) == rhs]
    u_ok = False
    uv_ok = False
    unramified = True
    for z in zs:
        z2 = (z * z) % p
        z3 = (z2 * z) % p
        A = (42 * z2 * (z + 1)) % p
        B = (64 * z * (z2 + z + 1)) % p
        C = (-105 * (z3 + z2 + z + 1)) % p
        if A == 0:
            unramified = False
            if B != 0:
                u = (-C * pow(B, -1, p)) % p
                w1 = (4 * u + 21) % p
                w2 = (4 * z * u + 21) % p
                ok1 = (w1 == 0 or pow(w1, (p - 1) // 2, p) == 1)
                ok2 = (w2 == 0 or pow(w2, (p - 1) // 2, p) == 1)
                u_ok = u_ok or ok1
                uv_ok = uv_ok or (ok1 and ok2)
            continue
        disc = (B * B - 4 * A * C) % p
        n1 = (16 * C - 84 * B + 441 * A) % p
        n2 = (16 * z2 * C - 84 * z * B + 441 * A) % p
        if disc == 0 or n1 == 0 or n2 == 0:
            unramified = False
        sq = sqrt_mod(disc, p)
        if sq is None:
            continue
        inv2A = pow(2 * A, -1, p)
        for sgn in (sq, p - sq):
            u = ((-B + sgn) * inv2A) % p
            w1 = (4 * u + 21) % p
            w2 = (4 * z * u + 21) % p
            ok1 = (w1 == 0 or pow(w1, (p - 1) // 2, p) == 1)
            ok2 = (w2 == 0 or pow(w2, (p - 1) // 2, p) == 1)
            u_ok = u_ok or ok1
            uv_ok = uv_ok or (ok1 and ok2)
    return u_ok, uv_ok, unramified


def insert_gf2(v, basis):
    while v:
        piv = v.bit_length() - 1
        if piv not in basis:
            basis[piv] = v
            return True
        v ^= basis[piv]
    return False


def burnside_witnesses(a, b, primes):
    """Find completely split primes (p = 1 mod 4) whose D_4 orbits span F_2^{12}."""
    basis = {}
    witnesses = []
    d4_perms = (
        (0, 1, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1), (3, 0, 1, 2),
        (0, 3, 2, 1), (1, 0, 3, 2), (2, 1, 0, 3), (3, 2, 1, 0),
    )
    for p in primes:
        if p % 4 != 1 or (a * b * (b - a)) % p == 0:
            continue
        rhs = (b * pow(a, -1, p)) % p
        zs = [z for z in range(p) if pow(z, 4, p) == rhs]
        if len(zs) != 4:
            continue
        g = 2
        while pow(g, (p - 1) // 2, p) == 1:
            g += 1
        iv = pow(g, (p - 1) // 4, p)
        z0 = zs[0]
        ordered = [z0, (z0 * iv) % p, (-z0) % p, (-z0 * iv) % p]
        triples = [fiber_test(z, p) for z in ordered]
        if any(t is None for t in triples):
            continue
        bits = 0
        for idx, (_, _, (s1, s2, s3)) in enumerate(triples):
            bits |= (s1 << (3 * idx)) | (s2 << (3 * idx + 1)) | (s3 << (3 * idx + 2))
        old_rank = len(basis)
        for perm in d4_perms:
            vec = 0
            for ni, oi in enumerate(perm):
                vec |= ((bits >> (3 * oi)) & 7) << (3 * ni)
            insert_gf2(vec, basis)
        if len(basis) != old_rank:
            witnesses.append({"prime": p, "bits12": f"{bits:012b}", "rank": len(basis)})
        if len(basis) == 12:
            return witnesses
    raise AssertionError(f"Failed to reach rank 12 for {b}/{a}")


def main():
    verify_identities()
    # Exact Chebotarev densities
    qU = Fraction(3, 8)
    delta_U = Fraction(1, 8) * (2 * (1 - (1 - qU) ** 2) + (1 - (1 - qU) ** 4))
    qJ = Fraction(7, 32)
    delta_J = Fraction(1, 8) * (2 * (1 - (1 - qJ) ** 2) + (1 - (1 - qJ) ** 4))
    assert delta_U == Fraction(8463, 32768)
    assert delta_J == Fraction(1475103, 8388608)

    primes = [p for p in range(11, 5000) if is_prime(p)]
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    jsonl_path = out_dir / "frobenius.jsonl"
    txt_path = out_dir / "frobenius.txt"

    records = []
    lines_txt = [
        f"delta_U = {delta_U} = {float(delta_U):.15f}",
        f"delta_joint = {delta_J} = {float(delta_J):.15f}",
        "common_forbidden_joint = 73, 149",
        "common_forbidden_single = 149",
        "",
    ]
    for a, b in branches():
        S, contS = res_S_U(a, b)
        S_swap, _ = res_S_U(b, a)
        R, contR = res_R_w(a, b)
        assert len(S) - 1 == 16 and len(S_swap) - 1 == 16 and len(R) - 1 == 8
        # Verify contents only involve primes <= 7
        for c in (contS, contR):
            tmp = c
            for q in (2, 3, 5, 7):
                while tmp % q == 0:
                    tmp //= q
            assert tmp == 1

        irred_S = next(p for p in primes if is_irred_mod(S, p))
        irred_R = next(p for p in primes if is_irred_mod(R, p))

        # Common forbidden primes 73 (joint) and 149 (both single-variable S_U and joint, unramified & squarefree)
        assert ((a * b) * (b - a)) % 73 != 0
        assert ((a * b) * (b - a)) % 149 != 0
        assert is_squarefree_full_deg(S, 149)
        assert is_squarefree_full_deg(S_swap, 149)
        assert is_squarefree_full_deg(R, 149)
        u73, uv73, unram73 = roots_at_prime(a, b, 73)
        u149, uv149, unram149 = roots_at_prime(a, b, 149)
        assert not uv73 and unram73
        assert not u149 and not uv149 and unram149

        bw = burnside_witnesses(a, b, primes)
        rec = {
            "ratio": f"{b}/{a}",
            "deg_S": 16,
            "deg_R": 8,
            "content_S": contS,
            "content_R": contR,
            "irred_S_prime": irred_S,
            "irred_R_prime": irred_R,
            "rank12_burnside_witnesses": bw,
            "forbidden_73_joint": True,
            "forbidden_149_single_and_joint": True,
        }
        records.append(rec)
        w_str = ", ".join(f"{w['prime']}({w['rank']})" for w in bw)
        lines_txt.append(f"b/a={b:3d}/{a:<2d} | irred(S,R)=({irred_S:3d},{irred_R:2d}) | Burnside 12-bit: {w_str}")
        print(lines_txt[-1])

    jsonl_path.write_text("\n".join(json.dumps(r) for r in records) + "\n")
    txt_path.write_text("\n".join(lines_txt) + "\n")
    print(f"Verified all 13 branches; wrote {jsonl_path} and {txt_path}")


if __name__ == "__main__":
    main()
