"""Certify Mordell-Weil rank lower bounds for E_{b/a} (genus 3) and C_{b/a} (genus 21)
across all 13 length-eight branches via p-adic abelian logarithms.
"""

import json
from math import gcd
from pathlib import Path


def branches():
    return [(a, b) for a in range(1, 106) for b in range(a + 1, 106)
            if 105 % (a * b) == 0 and gcd(a, b) == 1]


def vp(n, p):
    if n == 0:
        return 999
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def taylor_poly(roots, r):
    """Return coefficients [0, q_1, ..., q_d] of prod_{rt in roots} (r + h - rt)."""
    poly = [0, 1]
    for rt in roots:
        if rt == r:
            continue
        d = r - rt
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] += c * d
            nxt[i + 1] += c
        poly = nxt
    return poly


def padic_inv_series(c, deg_poly, p, prec):
    """Invert f(x) = sum_{k=1}^{deg_poly} c[k] x^k mod (z^len(c), p^prec)."""
    M = len(c)
    mod = p ** prec
    inv1 = pow(c[1], -1, mod)
    g = [0] * M
    g[1] = inv1
    gp = [[0] * M for _ in range(deg_poly + 1)]
    gp[1][1] = inv1
    for n in range(2, M):
        val = 0
        for k in range(2, deg_poly + 1):
            if k < len(c) and c[k]:
                val = (val + c[k] * gp[k][n]) % mod
        gn = (-val * inv1) % mod
        g[n] = gn
        gp[1][n] = gn
        for k in range(2, min(deg_poly + 1, n + 2)):
            if n + 1 < M:
                s = 0
                for j in range(1, n + 1):
                    if gp[k - 1][j] and g[n + 1 - j]:
                        s = (s + gp[k - 1][j] * g[n + 1 - j]) % mod
                gp[k][n + 1] = s
    return g


def padic_col_log(roots, p, h1, e_val, a, b, r, s, sp, forms, deg, M_t, prec, out_prec, scale_pow):
    """Integrate (u^ei v^ej dv / (b P'(u))) * a * b * p^{scale_pow} from (r, s) to (r, sp)."""
    mod = p ** prec
    d = sp - s
    deg_p = len(roots)
    qr = taylor_poly(roots, r)
    div_r = p ** (e_val + h1)
    c = [0] * deg
    for k in range(1, deg_p + 1):
        num = qr[k] * (p ** (k * h1))
        assert num % div_r == 0
        val = num // div_r
        if k == 1:
            assert val % p != 0
        else:
            assert vp(val, p) >= k - 1
        c[k] = val % mod
    g = padic_inv_series(c, deg_p, p, prec)

    qs = taylor_poly(roots, s)
    v_b = vp(b, p)
    b_unit = b // (p ** v_b)
    inv_bu = pow(b_unit, -1, p ** (prec + 5))
    zc = [0] * (deg_p + 1)
    for k in range(1, deg_p + 1):
        num = a * qs[k] * (d ** k)
        div_z = p ** (e_val + h1 + v_b)
        assert num % div_z == 0
        zc[k] = ((num // div_z) * inv_bu) % mod

    def pmul(A, B):
        res = [0] * M_t
        for i in range(M_t):
            if A[i]:
                for j in range(M_t - i):
                    if B[j]:
                        res[i + j] = (res[i + j] + A[i] * B[j]) % mod
        return res

    zt = zc + [0] * (M_t - len(zc))
    zpows = [[1] + [0] * (M_t - 1)]
    for k in range(1, deg):
        zpows.append(pmul(zpows[-1], zt))
    xt = [0] * M_t
    for k in range(1, deg):
        for j in range(M_t):
            xt[j] = (xt[j] + g[k] * zpows[k][j]) % mod

    # P'(r + p^{h1} x(t))
    denom = [0] * M_t
    xp = [1] + [0] * (M_t - 1)
    for k in range(1, deg_p + 1):
        coeff = (k * qr[k] * (p ** ((k - 1) * h1))) % mod
        for j in range(M_t):
            denom[j] = (denom[j] + coeff * xp[j]) % mod
        if k < deg_p:
            xp = pmul(xp, xt)

    inv_d0 = pow(denom[0], -1, mod)
    inv_denom = [0] * M_t
    inv_denom[0] = inv_d0
    for j in range(1, M_t):
        s_val = sum(denom[k] * inv_denom[j - k] for k in range(1, j + 1)) % mod
        inv_denom[j] = (-s_val * inv_d0) % mod

    ut = [r % mod] + [((p ** h1) * xt[j]) % mod for j in range(1, M_t)]
    vt = [s % mod, d % mod] + [0] * (M_t - 2)
    max_deg_form = max(ei for ei, _ in forms)
    upows = [[1] + [0] * (M_t - 1)]
    vpows = [[1] + [0] * (M_t - 1)]
    for _ in range(max_deg_form):
        upows.append(pmul(upows[-1], ut))
        vpows.append(pmul(vpows[-1], vt))
    # ensure enough vpows
    while len(vpows) <= max(ej for _, ej in forms):
        vpows.append(pmul(vpows[-1], vt))

    out = []
    for ei, ej in forms:
        prod = pmul(pmul(upows[ei], vpows[ej]), inv_denom)
        total = 0
        for j in range(M_t):
            jj = j + 1
            v = vp(jj, p)
            inv_unit = pow(jj // (p ** v), -1, mod)
            val_num = (prod[j] * d * a) % mod
            if scale_pow >= v:
                term = (val_num * (p ** (scale_pow - v)) * inv_unit) % mod
            else:
                term = ((val_num // (p ** (v - scale_pow))) * inv_unit) % mod
            total = (total + term) % mod
        out.append(total % (p ** out_prec))
    return out


def padic_echelon_rank(vecs, p, out_prec, max_allowed_piv):
    mod = p ** out_prec
    mat = [v[:] for v in vecs]
    ncols = len(mat[0])
    pivots = []
    used = set()
    for col in range(ncols):
        best_r = -1
        best_v = max_allowed_piv + 1
        for r in range(len(mat)):
            if r in used:
                continue
            val = mat[r][col] % mod
            if val == 0:
                continue
            v = vp(val, p)
            if v < best_v:
                best_v = v
                best_r = r
        if best_r == -1:
            continue
        used.add(best_r)
        pivots.append(best_v)
        pk = p ** best_v
        piv_unit = (mat[best_r][col] % mod) // pk
        inv_pu = pow(piv_unit, -1, mod)
        for r in range(len(mat)):
            if r in used:
                continue
            val = mat[r][col] % mod
            if val == 0:
                continue
            fac = ((val // pk) * inv_pu) % mod
            for c in range(ncols):
                mat[r][c] = (mat[r][c] - fac * mat[best_r][c]) % mod
    return len(pivots), pivots


def main():
    roots_E = [1, 9, 25, 49]
    forms_E = [(0, 0), (1, 0), (0, 1)]

    roots_C = [-7, -5, -3, -1, 1, 3, 5, 7]
    b10 = [(0, 1), (0, 3), (0, 5), (2, 1), (2, 3), (4, 1)]
    b01 = [(1, 0), (3, 0), (5, 0), (1, 2), (3, 2), (1, 4)]
    b11 = [(0, 0), (0, 2), (0, 4), (2, 0), (2, 2), (4, 0)]
    forms_C = b10 + b01 + b11

    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "ranks.jsonl"

    records = []
    for a, b in branches():
        # 1. E_{b/a} at l = 3 (deg = 25, out_prec = 35, max_piv <= 20 < tail >= 44)
        vecs_E = [
            padic_col_log(roots_E, 3, 1, 0, a, b, 9, 1, 25, forms_E, 25, 65, 55, 35, 4),
            padic_col_log(roots_E, 3, 1, 0, a, b, 9, 1, 49, forms_E, 25, 65, 55, 35, 4),
        ]
        for r, rp in ((1, 25), (1, 49)):
            v = padic_col_log(roots_E, 3, 1, 0, b, a, 9, r, rp, forms_E, 25, 65, 55, 35, 4)
            vecs_E.append([v[0], v[2], v[1]])
        rank_E, piv_E = padic_echelon_rank(vecs_E, 3, 35, 25)
        assert rank_E == 3

        # 2. C_{b/a} blocks A1, A2, A3 at l = 5 (deg = 40, M_t = 120, out_prec = 30, max_piv <= 20 < tail >= 35)
        vecs_C = []
        for r in (1, -1):
            for s, sp in ((-7, 3), (-3, 7), (-5, 5)):
                vecs_C.append(padic_col_log(roots_C, 5, 1, 0, a, b, r, s, sp, forms_C, 40, 120, 55, 30, 3))
        for s in (1, -1):
            for r, rp in ((-7, 3), (-3, 7), (-5, 5)):
                swapped = [(ej, ei) for ei, ej in forms_C]
                vecs_C.append(padic_col_log(roots_C, 5, 1, 0, b, a, s, r, rp, swapped, 40, 120, 55, 30, 3))

        rA1, pA1 = padic_echelon_rank([v[:6] for v in vecs_C], 5, 30, 20)
        rA2, pA2 = padic_echelon_rank([v[6:12] for v in vecs_C], 5, 30, 20)
        rA3, pA3 = padic_echelon_rank([v[12:] for v in vecs_C], 5, 30, 20)
        assert rA1 >= 3 and rA2 >= 3 and rA3 >= 4
        total_rank = rank_E + rA1 + rA2 + rA3

        rec = {
            "ratio": f"{b}/{a}",
            "rank_E_min": rank_E,
            "pivots_E_3adic": piv_E,
            "rank_A1_min": rA1,
            "pivots_A1_5adic": pA1,
            "rank_A2_min": rA2,
            "pivots_A2_5adic": pA2,
            "rank_A3_min": rA3,
            "pivots_A3_5adic": pA3,
            "rank_C_min": total_rank,
        }
        records.append(rec)
        print(f"b/a={b:3d}/{a:<2d}: rank(E)>={rank_E} piv3={piv_E}, "
              f"ranks(A1,A2,A3)>=({rA1},{rA2},{rA3}) max_piv5={max(pA1+pA2+pA3)}, rank(C)>={total_rank}")

    out_path.write_text("\n".join(json.dumps(r) for r in records) + "\n")
    print(f"Wrote {len(records)} k=8 rank certificates to {out_path}")


if __name__ == "__main__":
    main()
