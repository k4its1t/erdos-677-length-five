"""Check coverage, exact aggregate bounds, and independent arithmetic samples."""

from collections import Counter
from pathlib import Path
import json
from math import isqrt

from flint import ctx, fmpq_series, fmpz_poly, fq_default_ctx

from grid_logarithms import DiscIntegrals, PRODUCT_POLY, ROOTS, all_ratios, invert_series, valuation
from quotient_jacobian import QuotientJacobian
from quotient_order_short import order_residue


HERE = Path(__file__).resolve().parent


def load(pattern):
    return [json.loads(line) for file in HERE.glob(pattern)
            for line in file.read_text().splitlines()]


def check_inverse():
    engine = DiscIntegrals(2,100)
    cap = engine.terms + 1
    ctx.cap = cap
    modulus = int(engine.ring.modulus())
    for root in ROOTS:
        levels = [valuation(root-r,2) for r in ROOTS if root != r]
        scale = 2**(1+max(levels))
        norm = scale * 2**sum(levels)
        poly = PRODUCT_POLY(fmpz_poly([root,scale]))
        raw = [int(c//norm) for c in poly]
        rational_inverse = fmpq_series(raw,prec=cap).reversion()
        modular_inverse = invert_series(engine.ring(raw),engine.ring,cap)
        for i in range(cap):
            coefficient = rational_inverse[i]
            n,d = int(coefficient.numerator),int(coefficient.denominator)
            assert int(modular_inverse[i]) == n*pow(d,-1,modulus) % modulus


def direct_counts(prime, degree, ratios):
    field = fq_default_ctx(prime,degree,"u")
    def element(value):
        digits = []
        for _ in range(degree):
            value,r = divmod(value,prime)
            digits.append(r)
        return field(digits)
    size = prime**degree
    points = [element(i) for i in range(size)]
    delta = next(x for x in points if x != 0 and x**((size-1)//2) != 1)
    results = {ratio:0 for ratio in ratios}
    for scale in (field(1),delta):
        counts = Counter(str(x*((t:=scale*x*x)-1)*(t-4)*(t-9)) for x in points)
        for ratio in ratios:
            results[ratio] += sum(counts[str(x)]*counts[str(ratio*x)] for x in points)
            results[ratio] += sum(x**7 == ratio for x in points)
    assert all(value%2 == 0 for value in results.values())
    return {ratio:value//2 for ratio,value in results.items()}


def check_counts(orders):
    for row in orders:
        b,a = map(int,row["ratio"].split("/"))
        p = row["prime"]
        assert row["order"] % p == order_residue(a,b,p)
    for p in (11,13,17):
        relevant = [r for r in orders if r["prime"] == p]
        residue = {r["ratio"]:int(r["ratio"].split("/")[0]) *
                   pow(int(r["ratio"].split("/")[1]),-1,p) % p for r in relevant}
        for d in (1,2):
            data = direct_counts(p,d,set(residue.values()))
            assert all(data[residue[r["ratio"]]] == r["quotient_counts"][d-1] for r in relevant)


def check_group(orders):
    samples = [("2/1",13),("4/3",19),("12/1",31),("10/3",37)]
    for ratio,prime in samples:
        a,b = map(int,ratio.split("/")[::-1])
        order = next(r["order"] for r in orders if r["ratio"] == ratio and r["prime"] == prime)
        jac = QuotientJacobian(a,b,prime)
        x,y,z = [jac.point_class(p) for p in ((3,3),(1,-3),(0,0))]
        assert not jac.is_zero(x)
        assert jac.is_zero(jac.add(x,jac.negate(x)))
        left = jac.add(jac.add(x,y),z)
        right = jac.add(x,jac.add(y,z))
        assert jac.is_zero(jac.add(left,jac.negate(right)))
        assert jac.is_zero(jac.multiple(right,order))


def main():
    expected = {f"{b}/{a}" for a,b in all_ratios()}
    logs = load("results/log-minors-p2.jsonl")
    repeat = load("results/log-minors-p2-80.jsonl")
    assert {r["ratio"] for r in logs} == {r["ratio"] for r in repeat} == expected
    assert len(logs) == len(repeat) == len(expected) == 22
    for first,second in zip(logs,repeat):
        assert first["ratio"] == second["ratio"]
        for name,value in zip(("total","invariant","anti_invariant"),(15,6,9)):
            assert first[name]["rank"] == second[name]["rank"] == value
            assert first[name]["valuation"] == second[name]["valuation"]
    picard = load("results/quotient-picard.jsonl")
    assert {r["ratio"] for r in picard if r["picard_one"] and r["endomorphism_ring_Z"]} == expected
    for row in picard:
        assert any(isqrt(w["cm_norm"])**2 != w["cm_norm"] for w in row["witnesses"])
    bounds = {key:6 for key in expected}
    for row in load("results/residue-*.jsonl") + load("results/extended-residue-*.jsonl"):
        key = row["ratio"]
        bounds[key] = max(bounds[key],row["invariant_rank_lower"])
    assert Counter(bounds.values()) == {7:9,8:10,9:3}
    assert {k for k,v in bounds.items() if v == 9} == {"4/1","4/3","6/5"}
    orders = load("results/quotient-orders*.jsonl") + load("results/short-orders-*.jsonl")
    check_inverse()
    check_counts(orders)
    check_group(orders)
    print("All 22 log minors, 22 Picard certificates and rank totals agree.")
    print("Checked exact rational inverses, direct point counts and Jacobian arithmetic samples.")


if __name__ == "__main__":
    main()
