"""Certify smoothness, V4-splitting, absolute simplicity, pairwise non-isogeny,
End(Jac(E)) = Z, and Picard number one for all 13 length-eight branches.
"""

import json
from math import gcd, isqrt, lcm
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
    assert not (len(B) == 1 and B[0] == 0)
    if len(A) < len(B):
        return A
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
    if d <= 0 or poly[0] % p == 0:
        return False
    x = [0, 1]
    if poly_powmod(x, p ** d, poly, p) != x:
        return False
    tmp = d
    for q in (2, 3, 5, 7):
        if tmp % q == 0:
            xq = poly_powmod(x, p ** (d // q), poly, p)
            diff = xq[:] + [0] * max(0, 2 - len(xq))
            diff[1] = (diff[1] - 1) % p
            if len(poly_gcd(poly, diff, p)) > 1:
                return False
            while tmp % q == 0:
                tmp //= q
    return True


def mat_mul(A, B, p):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)]
            for i in range(n)]


def mat_pow(M, exp, p):
    n = len(M)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    b = [row[:] for row in M]
    while exp > 0:
        if exp & 1:
            res = mat_mul(res, b, p)
        b = mat_mul(b, b, p)
        exp >>= 1
    return res


def charpoly_mod(M, p):
    d = len(M)

    def det_mod(A):
        n = len(A)
        B = [row[:] for row in A]
        det = 1
        for i in range(n):
            piv = next((r for r in range(i, n) if B[r][i] != 0), -1)
            if piv == -1:
                return 0
            if piv != i:
                B[i], B[piv] = B[piv], B[i]
                det = (-det) % p
            val = B[i][i]
            det = (det * val) % p
            inv = pow(val, -1, p)
            for r in range(i + 1, n):
                if B[r][i]:
                    fac = (B[r][i] * inv) % p
                    for c in range(i, n):
                        B[r][c] = (B[r][c] - fac * B[i][c]) % p
        return det

    xs = list(range(d + 1))
    ys = [
        det_mod([[(x - M[r][c]) % p if r == c else (-M[r][c]) % p
                  for c in range(d)] for r in range(d)])
        for x in xs
    ]
    poly = [0] * (d + 1)
    for i in range(d + 1):
        num = [1]
        den = 1
        for j in range(d + 1):
            if i != j:
                num = poly_mul(num, [(-xs[j]) % p, 1], p)
                den = (den * (xs[i] - xs[j])) % p
        fac = (ys[i] * pow(den, -1, p)) % p
        for k in range(d + 1):
            poly[k] = (poly[k] + fac * num[k]) % p
    return poly


# Critical-value resultant of Q4(s) = (s-1)(s-9)(s-25)(s-49) and Q4(Z^2):
# Res_s(Q4'(s)/4, Q4(s)-S) = -(S^3 + 145152 S^2 - 3567255552 S - 78275778969600)
R_Q4 = [-78275778969600, -3567255552, 145152, 1]
R8_TILDE = poly_mul([-11025, 1], R_Q4)


def verify_critical_resultant():
    # Recompute Res_s(Q4'(s)/4, Q4(s) - S) directly by Bareiss + Lagrange interpolation
    from fractions import Fraction
    f_hi = [[1], [-84], [1974], [-12916], [11025, -1]]
    g_hi = [[1], [-63], [987], [-3229]]
    Z = [0]
    syl = []
    for shift in range(3):
        syl.append([Z] * shift + f_hi + [Z] * (2 - shift))
    for shift in range(4):
        syl.append([Z] * shift + g_hi + [Z] * (3 - shift))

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

    xs = [0, 1, 2, 3, 4]
    ys = [det_int([[sum(c * (x ** k) for k, c in enumerate(e)) for e in row] for row in syl]) for x in xs]
    poly = [Fraction(0)] * 5
    for i in range(5):
        num = [Fraction(1)]
        den = Fraction(1)
        for j in range(5):
            if i != j:
                num = poly_mul(num, [Fraction(-xs[j]), Fraction(1)])
                den *= Fraction(xs[i] - xs[j])
        fac = Fraction(ys[i]) / den
        for k in range(len(num)):
            poly[k] += fac * num[k]
    assert poly[4] == 0
    assert [-int(c) for c in poly[:4]] == R_Q4


def is_good_prime(a, b, p):
    if p <= 7 or (a * b * (b - a)) % p == 0:
        return False
    f1 = [c % p for c in R8_TILDE]
    f2 = [(c * pow(b, k, p) * pow(a, 4 - k, p)) % p for k, c in enumerate(R8_TILDE)]
    return len(poly_gcd(f1, f2, p)) == 1


def hw_v4_blocks(a, b, p):
    Q = [11025 % p, (-12916) % p, 1974 % p, (-84) % p, 1]
    pows = [[1]]
    for _ in range(p - 1):
        pows.append(poly_mul(pows[-1], Q, p))
    blocks = {
        "E": [(2, 2), (2, 4), (4, 2)],
        "A1": [(2, 1), (4, 1), (6, 1), (2, 3), (4, 3), (2, 5)],
        "A2": [(1, 2), (1, 4), (1, 6), (3, 2), (3, 4), (5, 2)],
        "A3": [(1, 1), (1, 3), (1, 5), (3, 1), (3, 3), (5, 1)],
    }
    res = {}
    for key, pts in blocks.items():
        d = len(pts)
        M = [[0] * d for _ in range(d)]
        for r, (i, j) in enumerate(pts):
            for c, (ip, jp) in enumerate(pts):
                du = (p * i - ip) // 2
                dv = (p * j - jp) // 2
                s = 0
                for m in range(p):
                    if dv < len(pows[m]) and du < len(pows[p - 1 - m]):
                        cu = pows[p - 1 - m][du]
                        cv = pows[m][dv]
                        if cu and cv:
                            s = (s + pow(a, m, p) * pow(b, p - 1 - m, p) * cv * cu) % p
                M[r][c] = s
        res[key] = M
    return res


def power_exponent(maximum):
    bound = 2 * maximum * maximum
    phi = list(range(bound + 1))
    for p in range(2, bound + 1):
        if phi[p] == p:
            for n in range(p, bound + 1, p):
                phi[n] -= phi[n] // p
    return lcm(*(n for n in range(1, bound + 1) if phi[n] <= maximum))


B_3 = power_exponent(30)      # 2*3*(2*3 - 1)
B_6 = power_exponent(132)     # 2*6*(2*6 - 1)
B_6_PAIR = power_exponent(144)  # 12 * 12


def howe_zhu_ok(h, p, B_d):
    d = len(h) - 1
    M = gcd(B_d, p ** d - 1)
    x = [0, 1]
    for j in range(1, d):
        if poly_powmod(x, (p ** j - 1) * M, h, p) == [1]:
            return False
    return True


def find_irred_3(p):
    for c1 in range(p):
        for c0 in range(1, p):
            if all((x * x * x + c1 * x + c0) % p != 0 for x in range(p)):
                return c0, c1
    raise RuntimeError


def count_E_ext(a, b, p, r):
    c_m42 = (-42) % p
    c_m64 = (-64) % p
    c_105 = 105 % p
    ba = (b * pow(a, -1, p)) % p
    if r == 1:
        hc = {}
        inf = 0
        for u in range(p):
            u2 = (u * u) % p
            u4 = (u2 * u2) % p
            if u4 == ba:
                inf += 1
            h = (u4 + c_m42 * u2 + c_m64 * u + c_105) % p
            hc[h] = hc.get(h, 0) + 1
        return inf + sum(cnt * hc.get((ba * k) % p, 0) for k, cnt in hc.items())
    if r == 2:
        d = next(c for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
        hc = {}
        inf = 0
        for x0 in range(p):
            for x1 in range(p):
                t0 = (x0 * x0 + d * x1 * x1) % p
                t1 = (2 * x0 * x1) % p
                f0 = (t0 * t0 + d * t1 * t1) % p
                f1 = (2 * t0 * t1) % p
                if f0 == ba and f1 == 0:
                    inf += 1
                h0 = (f0 + c_m42 * t0 + c_m64 * x0 + c_105) % p
                h1 = (f1 + c_m42 * t1 + c_m64 * x1) % p
                key = h0 * p + h1
                hc[key] = hc.get(key, 0) + 1
        aff = 0
        for key, cnt in hc.items():
            h0, h1 = divmod(key, p)
            k2 = ((ba * h0) % p) * p + ((ba * h1) % p)
            aff += cnt * hc.get(k2, 0)
        return inf + aff
    if r == 3:
        c0_ir, c1_ir = find_irred_3(p)
        hc = {}
        inf = 0
        p2 = p * p
        for u0 in range(p):
            for u1 in range(p):
                for u2 in range(p):
                    t0 = (u0 * u0 - 2 * c0_ir * u1 * u2) % p
                    t1 = (2 * u0 * u1 - 2 * c1_ir * u1 * u2 - c0_ir * u2 * u2) % p
                    t2 = (u1 * u1 + 2 * u0 * u2 - c1_ir * u2 * u2) % p
                    f0 = (t0 * t0 - 2 * c0_ir * t1 * t2) % p
                    f1 = (2 * t0 * t1 - 2 * c1_ir * t1 * t2 - c0_ir * t2 * t2) % p
                    f2 = (t1 * t1 + 2 * t0 * t2 - c1_ir * t2 * t2) % p
                    if f0 == ba and f1 == 0 and f2 == 0:
                        inf += 1
                    h0 = (f0 + c_m42 * t0 + c_m64 * u0 + c_105) % p
                    h1 = (f1 + c_m42 * t1 + c_m64 * u1) % p
                    h2 = (f2 + c_m42 * t2 + c_m64 * u2) % p
                    key = h0 * p2 + h1 * p + h2
                    hc[key] = hc.get(key, 0) + 1
        aff = 0
        for key, cnt in hc.items():
            h0 = key // p2
            rem = key % p2
            h1 = rem // p
            h2 = rem % p
            k2 = ((ba * h0) % p) * p2 + ((ba * h1) % p) * p + ((ba * h2) % p)
            aff += cnt * hc.get(k2, 0)
        return inf + aff
    raise ValueError(r)


def weil_poly_g3(a, b, p):
    N1 = count_E_ext(a, b, p, 1)
    N2 = count_E_ext(a, b, p, 2)
    N3 = count_E_ext(a, b, p, 3)
    t1 = p + 1 - N1
    t2 = p * p + 1 - N2
    t3 = p * p * p + 1 - N3
    e1 = t1
    assert (e1 * t1 - t2) % 2 == 0
    e2 = (e1 * t1 - t2) // 2
    assert (e2 * t1 - e1 * t2 + t3) % 3 == 0
    e3 = (e2 * t1 - e1 * t2 + t3) // 3
    a1, a2, a3 = -e1, e2, -e3
    f = [p ** 3, p * p * a1, p * a2, a3, a2, a1, 1]
    g = [a3 - 2 * p * a1, a2 - 3 * p, a1, 1]
    return [N1, N2, N3], f, g


def distinct_power_test(f, exp):
    for q in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97):
        fq = [c % q for c in f]
        if fq[0] == 0:
            continue
        df = [(i * fq[i]) % q for i in range(1, len(fq))]
        if len(poly_gcd(fq, df, q)) > 1:
            continue
        n = len(fq) - 1
        alpha = poly_powmod([0, 1], exp, fq, q)
        mat = [[0] * n for _ in range(n)]
        cur = alpha[:]
        for c in range(n):
            for r in range(min(len(cur), n)):
                mat[r][c] = cur[r]
            cur = poly_mod(poly_mul(cur, [0, 1], q), fq, q)
        cp = charpoly_mod(mat, q)
        dcp = [(i * cp[i]) % q for i in range(1, n + 1)]
        if len(poly_gcd(cp, dcp, q)) == 1:
            return q
    return None


def cubic_disc(g):
    d0, c0, b0, _ = g
    return b0 * b0 * c0 * c0 - 4 * c0 ** 3 - 4 * b0 ** 3 * d0 - 27 * d0 * d0 + 18 * b0 * c0 * d0


def cm_norm(g, p):
    c0, c1, c2, _ = g
    return (4 * p * c2 + c0) ** 2 - 4 * p * (4 * p + c1) ** 2


def is_square(n):
    if n < 0:
        return False
    r = isqrt(n)
    return r * r == n


def main():
    verify_critical_resultant()
    primes = [p for p in range(11, 220) if is_prime(p)]
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "geometry.jsonl"

    records = []
    for a, b in branches():
        good_prime = next(p for p in primes if is_good_prime(a, b, p))
        simple_primes = {}
        nonisog_prime = None

        for p in primes:
            if not is_good_prime(a, b, p):
                continue
            blks = hw_v4_blocks(a, b, p)
            cps = {}
            for key, M in blks.items():
                d = len(M)
                B_d = B_3 if d == 3 else B_6
                cp = charpoly_mod(M, p)
                cps[key] = cp
                if key not in simple_primes and is_irred_mod(cp, p) and howe_zhu_ok(cp, p, B_d):
                    simple_primes[key] = {"prime": p, "hw_charpoly": cp}

            if nonisog_prime is None and all(cps[k][0] != 0 for k in ("A1", "A2", "A3")):
                pw_cps = [charpoly_mod(mat_pow(blks[k], B_6_PAIR, p), p) for k in ("A1", "A2", "A3")]
                if len({tuple(x) for x in pw_cps}) == 3:
                    nonisog_prime = p

            if len(simple_primes) == 4 and nonisog_prime is not None:
                break

        assert len(simple_primes) == 4 and nonisog_prime is not None

        # Endomorphism ring End_{\bar Q}(Jac(E_{b/a})) = Z and Picard rank = 1
        end_candidates = []
        end_pair = None
        for p in primes:
            if p > 50:
                break
            if not is_good_prime(a, b, p):
                continue
            counts, f, g = weil_poly_g3(a, b, p)
            # Cross-check with Hasse-Witt (0,0) block mod p
            hw_e = charpoly_mod(hw_v4_blocks(a, b, p)["E"], p)
            # f(T) mod p == T^3 * hw_e(T) mod p
            assert [c % p for c in f[:3]] == [0, 0, 0]
            assert [c % p for c in f[3:]] == hw_e
            # Irreducibility of f over Q via auxiliary prime
            irred_q = next((q for q in primes if is_irred_mod([c % q for c in f], q)), None)
            if irred_q is None:
                continue
            aux_q = distinct_power_test(f, B_3)
            if aux_q is None:
                continue
            disc_g = cubic_disc(g)
            nm = cm_norm(g, p)
            assert disc_g > 0 and nm < 0
            end_candidates.append({
                "prime": p,
                "point_counts": counts,
                "weil_poly": f,
                "real_cubic": g,
                "irred_witness_prime": irred_q,
                "distinct_power_witness_prime": aux_q,
                "real_discriminant": disc_g,
                "cm_norm": nm,
            })
            for i in range(len(end_candidates)):
                for j in range(i + 1, len(end_candidates)):
                    c1, c2 = end_candidates[i], end_candidates[j]
                    d1, d2 = c1["real_discriminant"], c2["real_discriminant"]
                    n1, n2 = c1["cm_norm"], c2["cm_norm"]
                    gd = gcd(abs(d1), abs(d2))
                    gn = gcd(abs(n1), abs(n2))
                    diff_real = not is_square((abs(d1) // gd) * (abs(d2) // gd))
                    diff_cm = not is_square((abs(n1) // gn) * (abs(n2) // gn))
                    if diff_real and diff_cm:
                        end_pair = [c1, c2]
                        break
                if end_pair is not None:
                    break
            if end_pair is not None:
                break

        assert end_pair is not None

        rec = {
            "ratio": f"{b}/{a}",
            "good_prime": good_prime,
            "simple_blocks": simple_primes,
            "pairwise_nonisogenous_prime": nonisog_prime,
            "endomorphism_ring_Z": True,
            "picard_one": True,
            "endomorphism_witnesses": end_pair,
        }
        records.append(rec)
        print(f"b/a={b:3d}/{a:<2d}: good={good_prime}, "
              f"simple={[simple_primes[k]['prime'] for k in ('E','A1','A2','A3')]}, "
              f"nonisog={nonisog_prime}, "
              f"End=Z via p=({end_pair[0]['prime']},{end_pair[1]['prime']})")

    out_path.write_text("\n".join(json.dumps(r) for r in records) + "\n")
    print(f"Wrote {len(records)} k=8 geometry certificates to {out_path}")


if __name__ == "__main__":
    main()
