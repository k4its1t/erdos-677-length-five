"""Small Frobenius certificates for the genus-two Jacobians."""
from math import gcd
from flint import fmpz_poly, nmod_poly
import sympy as sy

from hyperlogs import sextic

PAIRS=((3,4),(2,3),(1,2),(1,3),(1,4),(1,6),(1,12))


def frobenius(coefficients, p):
    f=nmod_poly(coefficients,p)
    if f.degree()!=6 or f.gcd(f.derivative()).degree()!=0:
        return None
    residues={t*t%p for t in range(1,p)}
    ns=next(t for t in range(1,p) if t not in residues)
    def chi(t):
        t=t%p
        return 0 if t==0 else 1 if t in residues else -1
    def val(a,b):
        x,y=0,0
        for c in reversed(coefficients):
            x,y=(x*a+ns*y*b+c)%p,(x*b+y*a)%p
        return x,y
    one=p+2+sum(chi(int(f(x))) for x in range(p))
    two=p*p+2+sum(chi(x*x-ns*y*y) for a in range(p) for b in range(p)
                  for x,y in (val(a,b),))
    a1=one-p-1
    a2=(a1*a1+two-p*p-1)//2
    assert (a1*a1+two-p*p-1)%2==0
    poly=fmpz_poly([p*p,a1*p,a2,a1,1])
    return poly


def absolute_simple(poly, p):
    # A collision between powers of Frobenius roots would give a root of unity
    # in a splitting field of degree at most 24.
    if len(poly.factor()[1])!=1 or poly[2]%p==0:
        return False
    # phi(n) >= sqrt(n/2); this tests every possible primitive order.
    orders=[n for n in range(1,2*24**2+1) if sy.totient(n)<=24]
    # Instead of testing the large least common multiple of all orders,
    # use multiplication matrices and square-freeness for every order.
    t=sy.symbols('t')
    companion=sy.zeros(4)
    for i in range(3):
        companion[i+1,i]=1
    for i in range(4):
        companion[i,3]=-int(poly[i])
    for n in orders:
        power=(companion**n).charpoly(t).as_expr()
        if sy.degree(sy.gcd(power,power.diff(t)),t)>0:
            return False
    return True


def check_all():
    for a,b in PAIRS:
        pols={}
        simple=None
        for p in sy.primerange(7,120):
            poly=frobenius(sextic(a,b),p)
            if poly is None:
                continue
            if simple is None and absolute_simple(poly,p):
                simple=(p,poly)
            if any((a*x**5-b)%p==0 for x in range(p)):
                pols[p]=int(poly(1))
            if simple and len(pols)>=3 and all(gcd(*[n for q,n in pols.items() if p!=q])==1 for p in pols):
                break
        assert simple and all(gcd(*[n for q,n in pols.items() if p!=q])==1 for p in pols)
        print((a,b), "absolutely simple", simple, "torsion orders", pols, flush=True)


if __name__=='__main__':
    check_all()
