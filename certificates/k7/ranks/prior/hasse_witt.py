"""Certificates against low-genus quotients of the length-seven curves."""

from itertools import product
from math import gcd, isqrt
import json

from flint import nmod_mat, nmod_poly


P = [0, -36, 0, 49, 0, -14, 0, 1]
CRITICAL_SQUARES = [-619173642240000, 5276639821824, -8131898880, 823543]
BASIS = [(x, y) for x, y in product(range(1,6), repeat=2) if x+y<=6]


def good(a, b, p):
    scale = (b * pow(a, -1, p)) ** 2 % p
    left = nmod_poly(CRITICAL_SQUARES, p)
    right = nmod_poly([c*pow(scale,k,p) for k,c in enumerate(CRITICAL_SQUARES)], p)
    return left.degree()==3 and left.gcd(right).degree()==0


def power_table(p):
    polynom = nmod_poly(P,p)
    accum = nmod_poly([1],p)
    output = []
    for _ in range(p):
        output.append([*map(int,list(accum)), *([0]*(7*p-len(accum)))])
        accum *= polynom
    return output


def matrix(a,b,p,table):
    factors = [pow(a,j,p)*pow(b,p-1-j,p)%p for j in range(p)]
    entries = []
    for x,y in BASIS:
        row = []
        for u,v in BASIS:
            e, f = p*x-u, p*y-v
            if e<0 or f<0:
                row.append(0)
                continue
            lo, hi = (f+6)//7, p-1-(e+6)//7
            row.append(sum(factors[j]*table[p-1-j][e]*table[j][f]
                           for j in range(lo,hi+1) if (j-f)%2==0) % p)
        entries.append(row)
    return nmod_mat(entries,p)


def ratios():
    return [(a,b) for a in range(1,61) for b in range(a+1,61)
            if 60%(a*b)==0 and gcd(a,b)==1]


def main():
    pending = {pair: set(range(16)) for pair in ratios()}
    witnesses = {pair: [] for pair in pending}
    for p in range(11,1000,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        eligible = [(a,b) for a,b in pending if good(a,b,p)]
        if not eligible:
            continue
        table = power_table(p)
        for a, b in eligible:
            h = matrix(a,b,p,table).charpoly()
            assert h.degree()==15
            if not h[0]:
                continue
            degree_options = {0}
            degrees = []
            _, factors = h.factor()
            for factor, multiplicity in factors:
                degrees.extend([factor.degree()]*multiplicity)
                for _ in range(multiplicity):
                    degree_options |= {j+factor.degree() for j in degree_options}
            narrower = pending[a,b] & degree_options
            if narrower == pending[a,b]:
                continue
            pending[a,b] = narrower
            witnesses[a,b].append({"prime":p, "degrees": sorted(degrees),
                                  "polynomial":[*map(int,list(h))]})
            if narrower == {0,6,9,15}:
                print(json.dumps({"ratio":f"{b}/{a}","dimension_options":sorted(narrower),
                                   "witnesses":witnesses[a,b]}),flush=True)
                del pending[a,b]
        if not pending:
            break
    if pending:
        raise ArithmeticError(f"dimension bounds not certified for {pending}")


if __name__=="__main__":
    main()
