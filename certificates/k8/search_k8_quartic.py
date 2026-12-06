"""Exact continued-fraction and Worley consecutive-convergent exclusion
for Erdos #677 at length eight (k = 8).
"""

from argparse import ArgumentParser
import json
from math import gcd, isqrt
from pathlib import Path
import time


def branches():
    return [(a, b) for a in range(1, 106) for b in range(a + 1, 106)
            if 105 % (a * b) == 0 and gcd(a, b) == 1]


def H8(u):
    return (u + 5) * (u + 3) * (u - 1) * (u - 7)


def fourth_root_floor(n):
    """Exact floor(n^{1/4}) for integer n >= 0."""
    return isqrt(isqrt(n))


def verify_small_n(max_n=100):
    """Directly verify no disjoint k=8 collision exists for 0 <= n <= max_n (m unrestricted)."""
    # For m >= n + 8 >= 8, v = m^2 + 9m + 15 >= 151, where H8(v) is strictly increasing.
    for a, b in branches():
        for n in range(max_n + 1):
            u = n * n + 9 * n + 15
            target = b * H8(u)
            # Binary search m >= n + 8 with a * H8(m^2 + 9m + 15) >= target
            lo = n + 8
            hi = max(lo + 10, 4 * (n + 8))
            while a * H8(hi * hi + 9 * hi + 15) < target:
                hi *= 2
            while lo < hi:
                mid = (lo + hi) // 2
                v_mid = mid * mid + 9 * mid + 15
                if a * H8(v_mid) < target:
                    lo = mid + 1
                else:
                    hi = mid
            v = lo * lo + 9 * lo + 15
            assert a * H8(v) != target


def certified_cf_prefix(a, b, target_q):
    """Return common continued-fraction terms [a_0, a_1, ...] of theta = (b/a)^{1/4}
    until the convergent denominator exceeds target_q.
    """
    bits = 2 * target_q.bit_length() + 128
    for extra in (0, 256, 2048, 16384):
        shift = bits + extra
        B = 1 << shift
        num = b << (4 * shift)
        c = fourth_root_floor(num // a)
        assert a * (c ** 4) < num < a * ((c + 1) ** 4)
        # Parallel Euclidean algorithm on (c, B) and (c+1, B)
        terms = []
        n1, d1 = c, B
        n2, d2 = c + 1, B
        q_prev, q_curr = 0, 1
        while d1 > 0 and d2 > 0:
            q1, r1 = divmod(n1, d1)
            q2, r2 = divmod(n2, d2)
            if q1 != q2:
                break
            terms.append(q1)
            if len(terms) > 1:
                q_prev, q_curr = q_curr, q1 * q_curr + q_prev
                if q_curr > target_q:
                    return terms, B, c
            n1, d1 = d1, r1
            n2, d2 = d2, r2
    raise ArithmeticError(f"Failed to certify enough CF terms for {b}/{a}")


def check_curve_solution(a, b, u, v, curve_points):
    if u < 105:
        return
    assert a * H8(v) == b * H8(u)
    w1 = 4 * u + 21
    w2 = 4 * v + 21
    U = isqrt(w1)
    V = isqrt(w2)
    if U * U == w1 and V * V == w2 and U % 2 == 1 and V % 2 == 1:
        n = (U - 9) // 2
        m = (V - 9) // 2
        if m >= n + 8:
            raise AssertionError(f"Found disjoint collision {b}/{a}: n={n}, m={m}")
        curve_points.append({"n": n, "m": m, "u": u, "v": v})
    else:
        curve_points.append({"u": u, "v": v, "square_lift": False})


def check_candidate_direction(a, b, p, q, target_u, curve_points):
    """Test whether primitive (p, q) = (v/D, u/D) yields an integer solution (u, v)
    to a*H8(v) = b*H8(u) with 105 <= u <= target_u.
    """
    if q > target_u or p <= q:
        return
    # Necessary condition: 0 < theta - p/q < 12*theta / q^2 => b q^4 > a p^4
    delta = b * (q ** 4) - a * (p ** 4)
    if delta <= 0:
        return
    # From a*H8(Dp) = b*H8(Dq):
    # delta * D^4 = C2 * D^2 + C1 * D - C0
    # where C2 = 42*(b*q^2 - a*p^2), C1 = 64*(b*q - a*p), C0 = 105*(b - a) > 0.
    C2 = 42 * (b * q * q - a * p * p)
    if C2 <= 0:
        return
    C1 = 64 * (b * q - a * p)
    C0 = 105 * (b - a)
    d_hi = isqrt((C2 + C1) // delta) + 2
    d_lo = max(1, isqrt(max(0, (C2 - C0) // delta)) - 2)
    if d_hi - d_lo <= 16:
        for D in range(d_lo, d_hi + 1):
            if delta * (D ** 4) == C2 * D * D + C1 * D - C0:
                check_curve_solution(a, b, D * q, D * p, curve_points)
    else:
        if d_hi <= 200:
            for D in range(1, d_hi + 1):
                if delta * (D ** 4) == C2 * D * D + C1 * D - C0:
                    check_curve_solution(a, b, D * q, D * p, curve_points)
        else:
            lo = max(1, d_lo)
            hi = d_hi
            d_turn = isqrt(C2 // (2 * delta)) + 2
            while 4 * delta * (d_turn ** 3) <= 2 * C2 * d_turn + C1:
                d_turn += 1
            if lo < d_turn:
                for D in range(lo, min(d_turn, hi) + 1):
                    if delta * (D ** 4) == C2 * D * D + C1 * D - C0:
                        check_curve_solution(a, b, D * q, D * p, curve_points)
                lo = d_turn
            if lo <= hi:
                while lo <= hi:
                    mid = (lo + hi) // 2
                    val = delta * (mid ** 4) - C2 * mid * mid - C1 * mid + C0
                    if val == 0:
                        check_curve_solution(a, b, mid * q, mid * p, curve_points)
                        break
                    elif val < 0:
                        lo = mid + 1
                    else:
                        hi = mid - 1


def search_branch(a, b, digits):
    M_max = 10 ** digits
    target_u = M_max * M_max + 9 * M_max + 15
    terms, B, c_floor = certified_cf_prefix(a, b, target_u)

    # K = floor(12 * theta) + 1 where theta = (b/a)^{1/4}
    K = 12 * ((c_floor + 1) // B + 1) + 1
    # Tighter K: 12*(c_floor + 1)/B rounded up
    K = (12 * (c_floor + 1) + B - 1) // B

    directions_checked = 0
    curve_points = []
    # First check small q < terms[1] (convergent index i = 0 has q_0 = 1 < q_1 = terms[1])
    a0 = terms[0]
    a1 = terms[1]
    for q in range(1, min(a1, target_u + 1)):
        p_hi = ((c_floor + 1) * q) // B
        p_lo = max(q + 1, (c_floor * q) // B - K // q - 1)
        for p in range(p_lo, p_hi + 1):
            if gcd(p, q) == 1:
                directions_checked += 1
                check_candidate_direction(a, b, p, q, target_u, curve_points)

    # Convergents i >= 1: (p_{i-1}, q_{i-1}), (p_i, q_i)
    p_prev, q_prev = 1, 0
    p_curr, q_curr = a0, 1
    for i in range(1, len(terms) - 1):
        ai = terms[i]
        p_prev, p_curr = p_curr, ai * p_curr + p_prev
        q_prev, q_curr = q_curr, ai * q_curr + q_prev
        if q_curr > target_u:
            break
        a_next = terms[i + 1]
        directions_checked += 1
        check_candidate_direction(a, b, p_curr, q_curr, target_u, curve_points)

        if i % 2 == 0:
            for abs_s1 in range(1, K):
                s1 = -abs_s1
                r_max = min(a_next + 1, K // abs_s1 + abs_s1 + 1)
                for r1 in range(1, r_max + 1):
                    q = r1 * q_curr + s1 * q_prev
                    if 1 <= q <= target_u and q < (a_next * q_curr + q_prev):
                        p = r1 * p_curr + s1 * p_prev
                        if gcd(r1, abs_s1) == 1:
                            directions_checked += 1
                            check_candidate_direction(a, b, p, q, target_u, curve_points)
        else:
            if a_next <= 4 * K + 4:
                r_ranges = [range(1, a_next + 1)]
            else:
                r_ranges = [range(1, 2 * K + 2), range(max(1, a_next - 2 * K - 1), a_next + 1)]
            for rr in r_ranges:
                for r1 in rr:
                    q = r1 * q_curr + q_prev
                    if q <= target_u and q < (a_next * q_curr + q_prev):
                        p = r1 * p_curr + p_prev
                        directions_checked += 1
                        check_candidate_direction(a, b, p, q, target_u, curve_points)
            for s1 in range(2, K + 1):
                r_max = min(a_next, K // (s1 - 1) + 1)
                for r1 in range(1, r_max + 1):
                    if gcd(r1, s1) == 1:
                        q = r1 * q_curr + s1 * q_prev
                        if q <= target_u and q < (a_next * q_curr + q_prev):
                            p = r1 * p_curr + s1 * p_prev
                            directions_checked += 1
                            check_candidate_direction(a, b, p, q, target_u, curve_points)

    return {
        "ratio": f"{b}/{a}",
        "digits_excluded": digits,
        "worley_K": K,
        "cf_terms_used": len(terms),
        "max_partial_quotient": max(terms[1:]),
        "directions_checked": directions_checked,
        "overlapping_or_curve_hits": curve_points,
        "disjoint_collisions": 0,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=1000,
                        help="exclude all disjoint k=8 collisions with m <= 10^digits")
    args = parser.parse_args()

    t0 = time.time()
    verify_small_n(100)
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "quartic-exclusion.jsonl"

    records = []
    for a, b in branches():
        rec = search_branch(a, b, args.digits)
        records.append(rec)
        print(f"b/a={b:3d}/{a:<2d}: m<=10^{args.digits} excluded | cf_terms={rec['cf_terms_used']:4d}, "
              f"max_a={rec['max_partial_quotient']:5d}, dirs={rec['directions_checked']}")

    out_path.write_text("\n".join(json.dumps(r) for r in records) + "\n")
    print(f"All 13 k=8 branches excluded up to m <= 10^{args.digits} in {time.time() - t0:.2f}s -> {out_path}")


if __name__ == "__main__":
    main()
