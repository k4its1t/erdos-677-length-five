R<x> := PolynomialRing(Rationals());
a := 1; b := 6;
f := 25*(a*x^3-b)^2-16*(a*x^5-b)*(a*x-b);

SetSeed(6775);
searchBound := map< PowerStructure(RngOrd) -> Integers() |
                    order :-> Max(2, BachBound(order) div 10) >;
proofBound := map< PowerStructure(RngOrd) -> Integers() |
                   order :-> MinkowskiBound(order) >;
SetClassGroupBoundMaps(searchBound, proofBound);
C := HyperellipticCurve(f);
J := Jacobian(C);
expected := [elt<J | [((-1)*(x)^0+(1)*(x)^2),((18)*(x)^0+(-3)*(x)^1)],2>, elt<J | [((-1)*(x)^0+(1)*(x)^1),((-18)*(x)^0+(3)*(x)^3)],2>, elt<J | [((1)*(x)^0+(1)*(x)^1),((-18)*(x)^0+(3)*(x)^3)],2>, elt<J | [((2)*(x)^0+(3)*(x)^1+(1)*(x)^2),((48)*(x)^0+(27)*(x)^1)],2>, elt<J | [((-2)*(x)^0+(-1)*(x)^1+(1)*(x)^2),((-21)*(x)^1)],2>, elt<J | [((-4/3)*(x)^1+(1)*(x)^2),((18)*(x)^0+(-24)*(x)^1)],2>];
G, phi, finiteIndex, fullGroup, upper := MordellWeilGroupGenus2(J);
assert finiteIndex and fullGroup and upper eq 6;
assert Invariants(G) eq [0 : i in [1..6]];
preimage := [P @@ phi : P in expected];
assert [phi(P) : P in preimage] eq expected;
det := Determinant(Matrix(Integers(),[Eltseq(P) : P in preimage]));
assert Abs(det) eq 1;
print [a,b], Invariants(G), finiteIndex, fullGroup, det;
print expected;
