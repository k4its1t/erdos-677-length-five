R<x> := PolynomialRing(Rationals());
a := 1; b := 6;
f := 25*(a*x^3-b)^2-16*(a*x^5-b)*(a*x-b);

C := HyperellipticCurve(f);
J := Jacobian(C);
K := KummerSurface(J);
gens := [elt<J | [((-1)*(x)^0+(1)*(x)^2),((18)*(x)^0+(-3)*(x)^1)],2>, elt<J | [((-1)*(x)^0+(1)*(x)^1),((-18)*(x)^0+(3)*(x)^3)],2>, elt<J | [((1)*(x)^0+(1)*(x)^1),((-18)*(x)^0+(3)*(x)^3)],2>, elt<J | [((2)*(x)^0+(3)*(x)^1+(1)*(x)^2),((48)*(x)^0+(27)*(x)^1)],2>, elt<J | [((-2)*(x)^0+(-1)*(x)^1+(1)*(x)^2),((-21)*(x)^1)],2>, elt<J | [((-4/3)*(x)^1+(1)*(x)^2),((18)*(x)^0+(-24)*(x)^1)],2>];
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
