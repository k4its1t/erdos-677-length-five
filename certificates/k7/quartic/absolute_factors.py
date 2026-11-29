"""Search for good ordinary reductions with absolutely simple factors."""

import json
from math import gcd, isqrt, lcm

from flint import nmod_mat, nmod_poly
from hasse_witt import BASIS, good, matrix, power_table, ratios


def possible_orders(degree):
    phi_limit = (2*degree)*(2*degree-1)
    size = 2 * phi_limit**2
    phi = list(range(size+1))
    for prime in range(2,size+1):
        if phi[prime]==prime:
            for divisible in range(prime,size+1,prime):
                phi[divisible] -= phi[divisible]//prime
    return lcm(*(order for order in range(1,size+1) if phi[order]<=phi_limit))


def block_indices():
    return ([i for i,(x,y) in enumerate(BASIS) if (7-x-y)%2==0],
            [i for i,(x,y) in enumerate(BASIS) if (7-x-y)%2==1])


def certificate(poly,p,degree,possible):
    if not poly[0]:
        return None
    _, factors = poly.factor()
    if len(factors)!=1 or factors[0][1]!=1:
        return None
    x = nmod_poly([0,1],p)
    group_order = p**degree-1
    multiplier = gcd(group_order,possible)
    for r in range(1,degree):
        exponent = ((p**r-1)*multiplier) % group_order
        if x.pow_mod(exponent,poly)==1:
            return None
    return multiplier


def main():
    done = {pair: {} for pair in ratios()}
    basis = block_indices()
    possible = {degree:possible_orders(degree) for degree in (6,9)}
    for p in range(11,1000,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        eligible = [(a,b) for (a,b), records in done.items() if len(records)<2 and good(a,b,p)]
        if not eligible:
            continue
        table = power_table(p)
        for a,b in eligible:
            entries = matrix(a,b,p,table)
            for indices in basis:
                degree = len(indices)
                if degree in done[a,b]:
                    continue
                block = nmod_mat([[entries[i,j] for j in indices] for i in indices],p).charpoly()
                multiplier = certificate(block,p,degree,possible[degree])
                if multiplier is not None:
                    done[a,b][degree] = p, multiplier, [*map(int,list(block))]
            if len(done[a,b])==2:
                print(json.dumps({"ratio":f"{b}/{a}","factors":done[a,b]}),flush=True)
        if all(len(records)==2 for records in done.values()):
            break
    missing = [(a,b,records) for (a,b),records in done.items() if len(records)!=2]
    if missing:
        raise ArithmeticError(f"no certificate for {missing}")


if __name__=="__main__":
    main()
