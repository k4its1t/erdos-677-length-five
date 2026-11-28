"""Write the small, independently runnable Magma scripts for all seven cases."""
from pathlib import Path

from abelian_log_bound import GROUP_BASES


def poly(coefficients, variable="x"):
    terms = [f"({value})*({variable})^{degree}" for degree, value in enumerate(coefficients)
             if value not in (0, "0")]
    return "(" + "+".join(terms or ["0"]) + ")"


def expression(points):
    return ", ".join(f"elt<J | [{left},{right}],2>" for left, right in points)


def main():
    for (a, b), basis in GROUP_BASES.items():
        direct = [(poly(u), poly(v)) for u, v in basis]
        if (a, b) == (1, 12):
            reduced_model = "C := HyperellipticCurve(6*x*(4*x^2-1)^2,6*x^3-9);"
            height_basis = [(f"{2**(len(u)-1)}*{poly(u,'x/2')}",
                             f"4*(2*{poly(v,'x/2')}+6*(x/2)^3-9)") for u, v in basis]
        else:
            reduced_model = "C := HyperellipticCurve(f);"
            height_basis = direct
        rank = len(basis)
        intro = f"""R<x> := PolynomialRing(Rationals());
a := {a}; b := {b};
f := 25*(a*x^3-b)^2-16*(a*x^5-b)*(a*x-b);
"""
        magma_group = intro + f"""
SetSeed(6775);
searchBound := map< PowerStructure(RngOrd) -> Integers() |
                    order :-> Max(2, BachBound(order) div 10) >;
proofBound := map< PowerStructure(RngOrd) -> Integers() |
                   order :-> MinkowskiBound(order) >;
SetClassGroupBoundMaps(searchBound, proofBound);
{reduced_model}
J := Jacobian(C);
expected := [{expression(direct)}];
G, phi, finiteIndex, fullGroup, upper := MordellWeilGroupGenus2(J);
assert finiteIndex and fullGroup and upper eq {rank};
assert Invariants(G) eq [0 : i in [1..{rank}]];
preimage := [P @@ phi : P in expected];
assert [phi(P) : P in preimage] eq expected;
det := Determinant(Matrix(Integers(),[Eltseq(P) : P in preimage]));
assert Abs(det) eq 1;
print [a,b], Invariants(G), finiteIndex, fullGroup, det;
print expected;
"""
        magma_height = intro + f"""
C := HyperellipticCurve(f);
J := Jacobian(C);
K := KummerSurface(J);
gens := [{expression(height_basis)}];
function bitLength(P)
    Q := 2^6*P;
    projective := Eltseq(K!Q);
    common := LCM([Denominator(q) : q in projective]);
    integral := [Integers()!(common*q) : q in projective];
    divisor := GCD(integral);
    return Ilog(2, Max([Abs(t div divisor) : t in integral]))+1;
end function;
print [bitLength(P) : P in gens];
print [bitLength(gens[i]+gens[j]) : i,j in [1..#gens] | i lt j];
"""
        Path(f"basis-{a}-{b}.m").write_text(magma_group)
        Path(f"heights-{a}-{b}.m").write_text(magma_height)


if __name__ == "__main__":
    main()
