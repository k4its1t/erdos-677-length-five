"""Exhaustive classification of all overlapping equal-LCM pairs M_k(n) = M_k(n+d)
for 5 <= k <= 8 and 1 <= d < k.
"""

import json
from math import lcm
from pathlib import Path


def lcm_block(start, length):
    val = 1
    for i in range(1, length + 1):
        val = lcm(val, start + i)
    return val


def divisors(n):
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def classify_overlaps_for_k(k):
    """Find every pair (n, m) with 0 <= n < m < n + k and M_k(n) = M_k(m).

    Proof of completeness: if m = n + d (1 <= d < k) and M_k(n) = M_k(n + d), then
    every prime power p^e dividing n + k + 1 also divides some n + i (1 <= i <= k),
    hence p^e | (k + 1 - i) <= k, wait: for r in {1, ..., d}, every p^e | n + k + r
    divides some n + i (1 <= i <= k) so p^e <= k + r - 1 <= k + d - 1.
    Therefore n + k + 1 | Lambda_{k + d - 1} = lcm(1, ..., k + d - 1).
    """
    pairs = []
    for d in range(1, k):
        bound_lcm = lcm(*range(1, k + d))
        for val in divisors(bound_lcm):
            n = val - (k + 1)
            if n < 0:
                continue
            m = n + d
            # Verify necessary condition for all r in 1..d
            if any(bound_lcm % (n + k + r) != 0 for r in range(1, d + 1)):
                continue
            mn = lcm_block(n, k)
            mm = lcm_block(m, k)
            if mn == mm:
                pairs.append({
                    "k": k,
                    "n": n,
                    "m": m,
                    "overlap_shift": d,
                    "lcm": mn,
                    "lcm_str": f"{mn:,}",
                })
    pairs.sort(key=lambda r: (r["n"], r["m"]))
    return pairs


def main():
    expected_counts = {5: 4, 6: 3, 7: 7, 8: 7}
    summary = {}
    for k in (5, 6, 7, 8):
        pairs = classify_overlaps_for_k(k)
        assert len(pairs) == expected_counts[k], (k, len(pairs), pairs)
        summary[str(k)] = pairs
        print(f"k={k}: {len(pairs)} overlapping pairs:")
        for p in pairs:
            print(f"   n={p['n']:2d}, m={p['m']:2d} (d={p['overlap_shift']}), M_{k}={p['lcm']}")

    # Verify the k=8 triple M_8(5) = M_8(6) = M_8(7) = 360360
    assert lcm_block(5, 8) == lcm_block(6, 8) == lcm_block(7, 8) == 360360

    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "overlaps.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Wrote overlapping classifications to {out_path}")


if __name__ == "__main__":
    main()
