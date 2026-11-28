"""Period/logarithm and exact lattice checks for the genus-two tail."""
from argparse import ArgumentParser
from math import isqrt
from time import monotonic
import json

from flint import acb, arb, arb_mat, fmpq, fmpq_mat, fmpz, fmpz_mat, ctx

from hyperlogs import (sextic, roots_of, paths_for_factors, root_product,
                       full_period_matrix, real_period_coefficients)
from quadrature import branch_moments, rational_real_moments

# Mumford polynomials are listed by increasing degree.
GROUP_BASES = {
 (3,4): (((2,3,1),(18,39)),((-1,0,1),(12,-9)),((0,-1,1),(-12,9)),((0,'-4/3',1),(12,'8/3'))),
 (2,3): (((-1,0,1),(-9,6)),((-1,1),(-9,0,0,6)),((1,1),(-9,0,0,6)),
         ((-1,3,1),(21,-36)),((-2,1),(-9,0,0,-6))),
 (1,2): (((-4,0,1),(6,12)),((-1,0,1),(-6,3)),((-1,1),(6,0,0,-3)),
         ((-2,-1,1),(-16,-7))),
 (1,3): (((-1,0,1),(9,-3)),((1,1),(9,0,0,-3)),((-1,0,1),(-3,9)),
         ((-3,1),(39,0,0,3))),
 (1,4): (((-1,0,1),(12,-3)),((0,1,1),(-12,3)),((0,2,1),(12,12)),
         ((-2,1,1),(10,-1)),((-2,1),(-12,0,0,-3))),
 (1,6): (((-1,0,1),(18,-3)),((-1,1),(-18,0,0,3)),((1,1),(-18,0,0,3)),
         ((2,3,1),(48,27)),((-2,-1,1),(0,-21)),((0,'-4/3',1),(18,-24))),
 (1,12): ((('-1/4',0,1),(0,)),(('-1/2',1),(0,)),(('-1/2','-1/2',1),(3,6)),
          (('1/2',1),(9,0,0,-6)),((-1,'-3/2',1),(-15,-30)),((-1,0,1),(0,-6))),
}


def eval_poly(coeffs, x):
    result = arb(0)
    for c in reversed(coeffs):
        result = result*x + c
    return result


def points_in_divisor(case, datum):
    u,v = [list(map(fmpq,p)) for p in datum]
    if len(u)==3:
        root=(arb(u[1]**2-4*u[0])).sqrt()
        xx=((-arb(u[1])+root)/2,(-arb(u[1])-root)/2)
    else:
        xx=(arb(-u[0]),)
    result=[]
    for x in xx:
        y=eval_poly(v,x)
        if case==(1,12):
            y=4*(2*y+6*x**3-9)
            x=2*x
        assert (eval_poly(sextic(*case),x)-y*y).contains(0)
        result.append((acb(x),acb(y),False))
    if len(u)==2:
        top=v[3] if len(v)==4 else fmpq(0)
        if case==(1,12):
            top+=3
        assert abs(top)==3*case[0]
        result.append((acb(0),acb(top),True))
    return result


def fast_period(roots,i,a):
    x,y=roots[i:i+2]
    factors=paths_for_factors(roots[:i]+roots[i+2:],x,y)
    return branch_moments(factors,(x,y-x),2/(acb(0,1)*3*a),
                         start_singular=True,end_singular=True)


def fast_log(roots, point, a, b):
    z,y,at_inf=point
    if at_inf:
        adjusted=[1/r for r in roots]
        leading=3*b
    else:
        adjusted=roots
        leading=3*a
    idx=-1
    base=adjusted[idx]
    others=adjusted[:idx]
    path=paths_for_factors(others,base,z)
    delta=z-base
    leading_sqrt=delta.sqrt()
    endpoint=leading*leading_sqrt*root_product(path,z,False)
    sign=1 if endpoint.overlaps(y) else -1
    assert (sign*endpoint).overlaps(y) and not (-sign*endpoint).overlaps(y)
    logs=branch_moments(path,(base,delta),sign*leading_sqrt/leading,
                        start_singular=True,end_singular=False)
    return (-logs[1].real,-logs[0].real) if at_inf else tuple(p.real for p in logs)


def normalization(case):
    a,b=case
    coefficients=sextic(a,b)
    tt=monotonic()
    precision=ctx.prec
    with ctx.workprec(512):
        roots=roots_of(coefficients)
        periods=[fast_period(roots,i,a) for i in range(4)]
        full=full_period_matrix(periods)
        assert abs(full.det())>arb("1e-12")
        assert all(abs(x)<10**4 for x in full.inv().entries())
        period_basis=real_period_coefficients(periods)
        for i in (0,2):
            p,q=roots[i:i+2]
            if p.imag==q.imag==0:
                assert all(r.imag!=0 for r in roots if not (r.overlaps(p) or r.overlaps(q)))
                assert eval_poly(coefficients,(p.real+q.real)/2)<0
            else:
                assert p.conjugate().overlaps(q) and p.imag<0<q.imag
                assert eval_poly(coefficients,p.real)>0
            assert all(v.real.contains(0) for v in periods[i])
    assert ctx.prec==precision
    roots=roots_of(coefficients)
    periods={i: fast_period(roots,i,a) for i in (1,3)}
    print("real periods",round(monotonic()-tt,2),flush=True)
    real=arb_mat([[sum(periods[k][i].real*row[k] for k in periods) for row in period_basis]
                  for i in range(2)])
    assert all(abs(x)<10 for x in real.entries())
    inv=real.inv()
    assert all(abs(x)<100 for x in inv.entries())

    anchor=fast_log(roots,(acb(0),acb(3*b),False),a,b)
    has_real_roots=any(root.imag==0 for root in roots)
    left_root=max((r.real for r in roots if r.imag==0),default=None)
    assert not has_real_roots or left_root<0
    positives={}
    def cached(pt):
        x,y,at_inf=pt
        assert x.imag==0 and y.imag==0 and (y.real>0 or y.real<0)
        if at_inf:
            key='infinity'
            if key not in positives:
                left=cached((acb(1),acb(abs(3*(a-b))),False))
                i0,i1=rational_real_moments(coefficients[::-1],[1/r for r in roots],arb(0),arb(1))
                positives[key]=(left[0]+i1,left[1]+i0)
        else:
            assert not has_real_roots or x.real>left_root
            rational=x.real.unique_fmpz()
            key=int(rational) if rational is not None and x.real==arb(rational) else None
            if key is None or key not in positives:
                step=rational_real_moments(coefficients,roots,arb(0),x.real)
                result=tuple(u+v for u,v in zip(anchor,step))
                if key is None:
                    return result if y.real>0 else tuple(-s for s in result)
                positives[key]=result
        result=positives[key]
        return result if y.real>0 else tuple(-s for s in result)

    plus=cached((acb(0),acb(3*a),True))
    minus=tuple(-s for s in plus) # opposite lifts from the same branch point
    logs=[]
    for point_data in GROUP_BASES[case]:
        Q1,Q2=points_in_divisor(case,point_data)
        ell1,ell2=cached(Q1),cached(Q2)
        logs.append(tuple(2*(ell1[i]+ell2[i]-plus[i]-minus[i]) for i in range(2)))
    alpha=(arb(b)/a).root(5)
    endpoint=cached((acb(alpha),acb(5*(a*alpha**3-b)),False))
    ref=cached((acb(0),acb(3*b),False))
    logs.append(tuple(2*(x-y) for x,y in zip(endpoint,ref)))
    result=[]
    for P in logs:
        scaled=(inv*arb_mat([[coord] for coord in P])).entries()
        rounded=(item-int(item.mid().floor().unique_fmpz()) for item in scaled)
        terms=list(rounded)
        assert all(abs(x)<2 for x in terms)
        result.append(terms)
    print("log computation complete",round(monotonic()-tt,2),flush=True)
    return result


def nearest(ball):
    result=(ball+arb(1)/2).floor().unique_fmpz()
    assert result is not None
    return int(result)


def lattice_distance(logs, scale):
    rank=len(logs)-1
    rows=[[int(i==j) for j in range(rank)] + [nearest(value*scale) for value in pair]
          for i,pair in enumerate(logs[:-1])]
    rows.extend([[0]*rank+[scale,0],[0]*rank+[0,scale]])
    target=[nearest(value*scale) for value in logs[-1]]
    matrix=fmpz_mat(rows)
    reduced,change=matrix.lll(transform=True)
    assert change*matrix==reduced and abs(change.det())==1
    dual=fmpq_mat(reduced).inv()
    distance=fmpq(0)
    for j in range(rank+2):
        offset=target[0]*dual[rank,j]+target[1]*dual[rank+1,j]
        offset-=(offset+fmpq(1,2)).floor()
        norm=sum(dual[i,j]**2 for i in range(rank+2))
        distance=max(distance,offset**2/norm)
    return distance


def try_lattice(logs, coefficient_digits):
    rank=len(logs)-1
    M=10**coefficient_digits
    scale=isqrt((100*M)**(rank+2))
    for retry in range(8):
        result=lattice_distance(logs,scale)-rank*M*M
        if result>0 and isqrt(int(result.floor()))>rank*M+1:
            assert scale<10**13000
            print(json.dumps({"coefficient_exponent":coefficient_digits, "scale_bits":scale.bit_length(),
                              "distance_squared_positive":True, "retry":retry}),flush=True)
            return
        scale*=10
    raise ArithmeticError("unable to isolate target from the lattice")


def main():
    p=ArgumentParser()
    p.add_argument("a",type=int)
    p.add_argument("b",type=int)
    p.add_argument("--coefficient-digits",type=int)
    p.add_argument("--precision",type=int)
    args=p.parse_args()
    rank=len(GROUP_BASES[(args.a,args.b)])
    exp=args.coefficient_digits or {4:2000,5:2600,6:3200}[rank]
    ctx.prec=args.precision or ((exp+2)*(rank+2)*1661//1000+320)
    result=normalization((args.a,args.b))
    try_lattice(result,exp)

if __name__=="__main__":
    main()
