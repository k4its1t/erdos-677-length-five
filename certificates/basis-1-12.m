R<x> := PolynomialRing(Rationals());
a := 1; b := 12;
f := 25*(a*x^3-b)^2-16*(a*x^5-b)*(a*x-b);

SetSeed(6775);
searchBound := map< PowerStructure(RngOrd) -> Integers() |
                    order :-> Max(2, BachBound(order) div 10) >;
proofBound := map< PowerStructure(RngOrd) -> Integers() |
                   order :-> MinkowskiBound(order) >;
SetClassGroupBoundMaps(searchBound, proofBound);
C := HyperellipticCurve(6*x*(4*x^2-1)^2,6*x^3-9);
J := Jacobian(C);
expected := [elt<J | [((-1/4)*(x)^0+(1)*(x)^2),(0)],2>, elt<J | [((-1/2)*(x)^0+(1)*(x)^1),(0)],2>, elt<J | [((-1/2)*(x)^0+(-1/2)*(x)^1+(1)*(x)^2),((3)*(x)^0+(6)*(x)^1)],2>, elt<J | [((1/2)*(x)^0+(1)*(x)^1),((9)*(x)^0+(-6)*(x)^3)],2>, elt<J | [((-1)*(x)^0+(-3/2)*(x)^1+(1)*(x)^2),((-15)*(x)^0+(-30)*(x)^1)],2>, elt<J | [((-1)*(x)^0+(1)*(x)^2),((-6)*(x)^1)],2>];
G, phi, finiteIndex, fullGroup, upper := MordellWeilGroupGenus2(J);
assert finiteIndex and fullGroup and upper eq 6;
assert Invariants(G) eq [0 : i in [1..6]];
preimage := [P @@ phi : P in expected];
assert [phi(P) : P in preimage] eq expected;
det := Determinant(Matrix(Integers(),[Eltseq(P) : P in preimage]));
assert Abs(det) eq 1;
print [a,b], Invariants(G), finiteIndex, fullGroup, det;
print expected;
