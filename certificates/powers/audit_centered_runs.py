from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
import json
from math import gcd, lcm, prod
from pathlib import Path
from random import Random

from Erdos677CenteredRunge import bounded_fractions, maximum_later_start


def ratios_from_lcm(k):
    integer = lcm(*range(1, k + 1)) // k
    basis = []
    divisor = 2
    while divisor ** 2 <= integer:
        exponent = 0
        while integer % divisor == 0:
            integer //= divisor
            exponent += 1
        if exponent >= 2:
            basis.append((divisor, exponent))
        divisor += 1
    ratios = set()
    for exponents in product(*(range(-e, e + 1) for _, e in basis)):
        if gcd(k, *exponents) <= 1:
            continue
        ratio = prod(Fraction(p) ** e for (p, _), e in zip(basis, exponents))
        if ratio > 1:
            ratios.add(str(ratio))
    return ratios


def check_farey():
    random = Random(677)
    for _ in range(350):
        denominator = 2 ** random.randint(2, 7)
        order = random.randint(2, 35)
        lower = random.randint(denominator, 2 * denominator)
        upper = lower + random.randint(1, denominator)
        observed = set(bounded_fractions(lower, upper, denominator, order))
        exact = {(p, q) for q in range(1, order + 1)
                 for p in range(lower * q // denominator + 1, 3 * q + 1)
                 if p * denominator < upper * q and gcd(p, q) == 1}
        assert observed == exact


def main():
    parser = ArgumentParser()
    parser.add_argument("--last", type=int, default=112)
    args = parser.parse_args()
    root = Path(__file__).parent
    entries = {}
    for path in sorted(root.glob("centered-*.jsonl")):
        for line in path.read_text().splitlines():
            if not (line.startswith("{") and line.endswith("}")):
                continue
            record = json.loads(line)
            key = record["length"], record["product_ratio"]
            assert entries.get(key, record) == record
            entries[key] = record

    table = {}
    for k in range(7, args.last + 1):
        subset = {ratio: data for (length, ratio), data in entries.items() if length == k}
        target = ratios_from_lcm(k)
        assert set(subset) == target, (k, sorted(target - set(subset)), sorted(set(subset) - target))
        for ratio, data in subset.items():
            value = Fraction(ratio)
            assert not data["disjoint_product_pairs"] and not data["lcm_collisions"]
            power = data["common_power"]
            assert power > 1 and k % power == 0
            assert data["start_cutoff"] == maximum_later_start(k, value.denominator, value.numerator, power)
            assert data["start_cutoff"] < (16 * k) ** (2 * k // power + 7)
        table[k] = subset.values()

    for first in (7, 33):
        entries = [record for k in range(first, args.last + 1) for record in table[k]]
        print(first, args.last, len(entries), sum(r["fractions_checked"] for r in entries),
              max(map(lambda r: len(str(r["start_cutoff"])), entries)))
    check_farey()
    print("Independent ratio audit and 350 bounded-Farey comparisons passed.")


if __name__ == "__main__":
    main()
