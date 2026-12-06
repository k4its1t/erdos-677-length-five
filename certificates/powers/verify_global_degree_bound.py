"""Certify the global slope-degree exclusion corollary for rational-power branches
across all k >= 1, combining the defect budget with the k <= 112 centered Runge audit.
"""

from fractions import Fraction
import json
from math import gcd, lcm
from pathlib import Path

from Erdos677CenteredRunge import maximum_later_start, power_ratios, primes_through


def vp(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def max_admissible_power(k):
    best = 0
    for p in primes_through(k):
        pw = p
        e = 1
        while pw * p <= k:
            pw *= p
            e += 1
        best = max(best, e - vp(k, p))
    return best


def main():
    # 1. Verify elementary bound: for h <= 24 and g >= 2 with 2^g <= g * h, we must have g <= 7 and k = g * h <= 168.
    for g in range(8, 60):
        assert (1 << g) > g * 24

    # 2. Load verified 7 <= k <= 112 centered Runge records.
    root = Path(__file__).resolve().parent
    entries = {}
    for path in sorted(root.glob("centered-*.jsonl")):
        for line in path.read_text().splitlines():
            if not (line.startswith("{") and line.endswith("}")):
                continue
            rec = json.loads(line)
            assert not rec["disjoint_product_pairs"] and not rec["lcm_collisions"]
            k = rec["length"]
            entries[(k, rec["product_ratio"])] = rec

    for k in range(7, 113):
        expected = {str(Fraction(b, a)) for a, b in power_ratios(k)}
        observed = {ratio for (length, ratio) in entries if length == k}
        assert observed == expected, (k, expected - observed, observed - expected)

    # Verify k <= 6 has no proper rational-power ratios
    for k in range(1, 7):
        assert power_ratios(k) == []

    # 3. Check every k in [1, 300] for proper rational-power branches with h <= 24.
    uncovered = {}
    for h in range(1, 25):
        branches_above_112 = []
        for g in range(2, 12):
            k = g * h
            if (1 << g) > k:
                break
            if k <= 112:
                continue
            # Check exact admissible ratios for this k with power g
            if max_admissible_power(k) >= g:
                for a, b in power_ratios(k):
                    # check if reduced degree equals h
                    # common power of (a, b) dividing k
                    res = a * b
                    cg = k
                    for p in primes_through(k):
                        e = 0
                        while res % p == 0:
                            res //= p
                            e += 1
                        cg = gcd(cg, e)
                    if k // cg == h:
                        cutoff = maximum_later_start(k, a, b, cg)
                        branches_above_112.append({
                            "k": k,
                            "g": cg,
                            "ratio": f"{b}/{a}",
                            "centered_runge_cutoff": cutoff,
                            "cutoff_digits": len(str(cutoff)),
                        })
        if branches_above_112:
            uncovered[str(h)] = branches_above_112

    excluded_degrees = [h for h in range(1, 25) if str(h) not in uncovered]
    assert excluded_degrees == list(range(1, 19)) + [20, 22, 24]

    out = {
        "covered_lengths_by_archive": [7, 112],
        "archived_branch_count": len(entries),
        "globally_excluded_slope_degrees": excluded_degrees,
        "smallest_uncovered_branches": uncovered,
    }
    out_path = root / "global-degree-bound.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print("Globally excluded proper rational-power slope degrees:", excluded_degrees)
    for h_str, lst in uncovered.items():
        print(f"  First uncovered h={h_str}: {lst}")
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
