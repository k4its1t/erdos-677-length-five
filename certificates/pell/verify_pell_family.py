"""Verify the infinite Pell family (k_r + t_r sqrt(3)) = (2 + sqrt(3))^r of
fourth-order shifted-square reductions for Erdos #677.
"""

from fractions import Fraction
import json
from pathlib import Path


def pell_sequence(count):
    """Generate (r, k_r, t_r) for (2 + sqrt(3))^r, r = 1..count."""
    k, t = 2, 1
    out = []
    for r in range(1, count + 1):
        out.append((r, k, t))
        k, t = 2 * k + 3 * t, k + 2 * t
    return out


def verify_member(r, k, t):
    assert k * k - 3 * t * t == 1
    is_even = (k % 2 == 0)
    if is_even:
        assert t % 2 == 1
        s = t
        roots = [(2 * j - 1) ** 2 - s * s for j in range(1, k // 2 + 1)]
        assert len(roots) == k // 2
        assert sum(roots) == 0
        assert roots.count(0) == 1
        sum_sq = sum(x * x for x in roots)
        expected_sum_sq = Fraction(2 * k * (k * k - 1) * (k * k - 4), 45)
        assert expected_sum_sq.denominator == 1
        assert sum_sq == expected_sum_sq.numerator
        # Exact polynomial identity 2^k P_k(n) = H_k(U) where U = (2n + k + 1)^2 - s^2
        if k <= 400:
            for n in (0, 1, 5, 17):
                U = (2 * n + k + 1) ** 2 - s * s
                lhs = 1 << k
                for i in range(1, k + 1):
                    lhs *= (n + i)
                rhs = 1
                for rt in roots:
                    rhs *= (U - rt)
                assert lhs == rhs
        deg_H = k // 2
        approx_exp = Fraction(2 * k, k - 2)
        rad_exp = Fraction(1) - Fraction(8, k * (k - 2))
    else:
        assert t % 2 == 0
        s = t // 2
        roots = [-s * s] + [j * j - s * s for j in range(1, (k - 1) // 2 + 1)] * 2
        assert len(roots) == k
        assert sum(roots) == 0
        assert roots.count(0) == 2
        sum_sq = sum(x * x for x in roots)
        expected_sum_sq = Fraction(k * (k * k - 1) * (k * k - 4), 180)
        assert expected_sum_sq.denominator == 1
        assert sum_sq == expected_sum_sq.numerator
        # Exact polynomial identity P_k(n)^2 = H_k(U) where U = (n + (k+1)/2)^2 - s^2
        if k <= 150:
            for n in (0, 1, 5, 17):
                U = (n + (k + 1) // 2) ** 2 - s * s
                P = 1
                for i in range(1, k + 1):
                    P *= (n + i)
                rhs = 1
                for rt in roots:
                    rhs *= (U - rt)
                assert P * P == rhs
        deg_H = k
        approx_exp = Fraction(2 * k, k - 2)
        rad_exp = Fraction(1) - Fraction(4, k * (k - 2))

    # Check the four captured grid cells: shifts (c0 - s, c0 + s)
    assert s > 0
    if is_even:
        shift_minus = (k + 1 - s) // 2
        shift_plus = (k + 1 + s) // 2
        assert 1 <= shift_minus < shift_plus <= k
    else:
        shift_minus = (k + 1) // 2 - s
        shift_plus = (k + 1) // 2 + s
        assert 1 <= shift_minus < shift_plus <= k

    return {
        "r": r,
        "k": k,
        "t": t,
        "parity": "even" if is_even else "odd",
        "s": s,
        "captured_shifts": [shift_minus, shift_plus],
        "deg_H": deg_H,
        "zero_multiplicity": 1 if is_even else 2,
        "sum_of_roots": 0,
        "sum_of_squared_roots": sum_sq,
        "roth_approx_exponent": str(approx_exp),
        "abc_radical_exponent": str(rad_exp),
    }


def main():
    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "pell-family.json"

    records = []
    for r, k, t in pell_sequence(6):
        if r == 1:
            # Degenerate base case k=2, t=1 (sum of roots = 0, no degree > 1)
            assert k == 2 and t == 1
            continue
        rec = verify_member(r, k, t)
        records.append(rec)
        print(f"r={r}: k={k:4d}, t={t:3d}, s={rec['s']:3d}, deg_H={rec['deg_H']:4d}, "
              f"approx_exp={rec['roth_approx_exponent']}, abc_rad_exp={rec['abc_radical_exponent']}")

    out_path.write_text(json.dumps(records, indent=2) + "\n")
    print(f"Verified Pell family members r=2..6 -> {out_path}")


if __name__ == "__main__":
    main()
