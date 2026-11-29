"""Certify quotient group orders using five extensions and Weil constraints."""

from argparse import ArgumentParser
import json
from math import comb
from pathlib import Path

from flint import arb, arb_poly, ctx, fmpz_poly, nmod_mat

from quotient_orders import count, smooth
from quotient_jacobian import QuotientJacobian


def real_polynomial_top(p, counts):
    sums = [p**i + 1-c for i,c in enumerate(counts,1)]
    c = [1]
    for i in range(1,6):
        q,r = divmod(-sum(c[i-j]*sums[j-1] for j in range(1,i+1)),i)
        assert not r
        c.append(q)
    h = [0]*7
    for j in range(6,0,-1):
        h[j] = c[6-j] - sum(h[k]*comb(k,(k-j)//2)*p**((k-j)//2)
                            for k in range(j+2,7,2))
    return fmpz_poly(h)


def order_residue(a,b,p):
    primitive = [0,-36,0,49,0,-14,0,1]
    basis = [(i,j) for i in range(1,6) for j in range(1,6)
             if i+j <= 6 and (7-i-j) % 2 == 0]
    from flint import nmod_poly
    poly = nmod_poly(primitive,p)
    powers = [nmod_poly([1],p)]
    for _ in range(1,p):
        powers.append(powers[-1]*poly)
    entries = []
    for row,(i,j) in enumerate(basis):
        values = []
        for col,(u,v) in enumerate(basis):
            e,f = p*i-u,p*j-v
            value = int(row==col) - sum(
                pow(a,k,p)*pow(b,p-1-k,p)*int(powers[p-1-k][e])*int(powers[k][f])
                for k in range(p))
            values.append(value%p)
        entries.append(values)
    return int(nmod_mat(entries,p).det())


def compatible_orders(h,p,residue):
    real_eval = arb_poly(h.coeffs())
    critical = [z.real for z,m in h.derivative().complex_roots() for _ in range(m)]
    critical.sort(key=lambda x: float(x.mid()))
    assert len(critical) == 5 and all(x >= y for x,y in zip(critical[1:],critical[:-1]))
    edge = 2*arb(p).sqrt()
    lower_bounds = [-real_eval(-edge),-real_eval(edge),
                    *(-real_eval(critical[i]) for i in (1,3))]
    upper_bounds = [-real_eval(critical[i]) for i in (0,2,4)]
    lo = max(int(b.lower().ceil().unique_fmpz()) for b in lower_bounds)
    hi = min(int(b.upper().floor().unique_fmpz()) for b in upper_bounds)
    base = int(h(p+1))
    lo += (residue-base-lo) % p
    return [base+c for c in range(lo,hi+1,p)]


def exact_order(a,b,p,candidates):
    jacobian = QuotientJacobian(a,b,p)
    for point in ((3,3),(2,-3),(1,-3),(0,1),(3,0),(0,3),(2,1)):
        if len(candidates) == 1:
            return candidates[0]
        divisor = jacobian.point_class(point)
        delta = jacobian.multiple(divisor,p)
        gaps = [y-x for x,y in zip(candidates,candidates[1:])]
        value = jacobian.multiple(divisor,candidates[0])
        survivors = []
        for i,n in enumerate(candidates):
            if i:
                gap = gaps[i-1]
                step = delta if gap == p else jacobian.multiple(delta,gap//p)
                value = jacobian.add(value,step)
            if jacobian.is_zero(value):
                survivors.append(n)
        assert survivors, "inconsistent finite order constraints"
        candidates = survivors
    if len(candidates) == 1:
        return candidates[0]
    raise ArithmeticError(f"{len(candidates)} orders remain")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prime",type=int)
    parser.add_argument("--candidate-only",action="store_true")
    parser.add_argument("--counter", default=str(Path(__file__).with_name("quotient_counts")))
    parser.add_argument("--ratio", nargs="+", default=["10/3","12/1"])
    args = parser.parse_args()
    p = args.prime
    ctx.prec = 160
    branches = [(int(s.split("/")[1]),int(s.split("/")[0])) for s in args.ratio]
    branches = [(a,b) for a,b in branches if smooth(a,b,p)]
    residues = sorted({b*pow(a,-1,p)%p for a,b in branches})
    if not residues:
        return
    counts = [count(p,d,residues,args.counter) for d in range(1,6)]
    for a,b in branches:
        ratio = b*pow(a,-1,p)%p
        sequence = [record[ratio] for record in counts]
        h = real_polynomial_top(p,sequence)
        residue = order_residue(a,b,p)
        candidates = compatible_orders(h,p,residue)
        record = {"ratio":f"{b}/{a}", "prime":p, "counts":sequence, "residue":residue,
                  "candidate_count":len(candidates), "interval":[candidates[0],candidates[-1]]}
        if not args.candidate_only:
            record["order"] = exact_order(a,b,p,candidates)
        print(json.dumps(record),flush=True)


if __name__ == "__main__":
    main()
