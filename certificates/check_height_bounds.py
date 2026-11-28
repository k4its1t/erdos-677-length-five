"""Certify sufficient Néron–Tate matrix lower bounds from exact Kummer bit lengths."""
from ast import literal_eval
from itertools import combinations
from pathlib import Path
import json

from flint import arb, arb_mat, ctx, fmpq, fmpz_poly

from abelian_log_bound import GROUP_BASES
from hyperlogs import roots_of, sextic

TARGET = fmpq(1, 1000000)


def archimedean_constants(a,b):
    coeff=sextic(a,b)
    roots=roots_of(coeff)
    assert all((abs(x)>0 and abs(x)<32) for x in roots)
    assert all(abs(x-y)>arb(1)/16 for x,y in combinations(roots,2))
    assert 0<coeff[-1]<128
    # Bounds for the coefficients in Stoll 1999, (10.2)-(10.3).
    # The largest bracket in the a-coefficients is <2^60; multiplying by
    # the leading coefficient squared times rr costs at most 34 bits.
    a_bound,b_bound=2**100,2**40
    arch=(arb(400).log()+2*arb(a_bound).log()+arb(b_bound).log())
    assert arch<180
    # f has six roots of modulus <32 and leading coefficient <2^7.
    # Its discriminant is below 2^(30*6+10*7).
    p_adic=arb(2).log()*(250+8)
    assert p_adic<180
    assert (arch+p_adic)/3<120
    assert (4*arb(max(abs(c) for c in coeff)).log()+arb(2744).log())/3<20
    return 20,120


def bits_to_canonical(bits, powers, upper, lower):
    # log(2)^(bits-1) <= log(H), with H positive primitive max coordinate.
    log2=arb(2).log()
    lo=(bits-1)*log2-lower
    hi=bits*log2+upper
    center=(lo+hi)/2
    radius=(hi-lo)/2
    return (center+arb(0,radius))/powers


def certified_gram(a,b,delta):
    path=Path(f'heights-{a}-{b}.json')
    data=json.loads(path.read_text())
    assert data['success'],data
    rank=len(GROUP_BASES[a,b])
    output=data['stdout']
    bounds=[literal_eval('['+line.split(']')[0]+']') for line in output.split('[')[1:3]]
    assert len(bounds[0])==rank and len(bounds[1])==rank*(rank-1)//2
    upper,lower=archimedean_constants(a,b)
    scaled=[list(bits_to_canonical(n,4**delta,upper,lower) for n in row) for row in bounds]
    diag,cross=scaled
    assert all(h<10 for h in diag)
    gram=[[diag[i] if i==j else arb(0) for j in range(rank)] for i in range(rank)]
    for (i,j),height in zip(combinations(range(rank),2),cross):
        gram[i][j]=gram[j][i]=(height-diag[i]-diag[j])/2
    for i in range(rank):
        gram[i][i]-=TARGET
    determinants=[arb_mat([row[:d] for row in gram[:d]]).det() for d in range(1,rank+1)]
    assert all(det.lower()>0 for det in determinants), (a,b,determinants)
    return [det.lower().str(7) for det in determinants]


def main():
    ctx.prec=380
    for a,b in GROUP_BASES:
        minors=certified_gram(a,b,6)
        r=len(GROUP_BASES[a,b])
        g=2*(r+3)
        coefficient_digits={4:2000,5:2600,6:3200}[r]
        main_constant=(10*(g+2))**(13*(g+2)**2//2)*32*10**(20*(r+3))
        assert main_constant < 10**(2*coefficient_digits-50)
        print((a,b),'rank',r,'Gram minors',minors,'coefficient_digits',coefficient_digits,flush=True)


if __name__=='__main__':
    main()
