R<x> := PolynomialRing(Rationals());
a := 1; b := 12;
f := 25*(a*x^3-b)^2-16*(a*x^5-b)*(a*x-b);

C := HyperellipticCurve(f);
J := Jacobian(C);
K := KummerSurface(J);
gens := [elt<J | [4*((-1/4)*(x/2)^0+(1)*(x/2)^2),4*(2*(0)+6*(x/2)^3-9)],2>, elt<J | [2*((-1/2)*(x/2)^0+(1)*(x/2)^1),4*(2*(0)+6*(x/2)^3-9)],2>, elt<J | [4*((-1/2)*(x/2)^0+(-1/2)*(x/2)^1+(1)*(x/2)^2),4*(2*((3)*(x/2)^0+(6)*(x/2)^1)+6*(x/2)^3-9)],2>, elt<J | [2*((1/2)*(x/2)^0+(1)*(x/2)^1),4*(2*((9)*(x/2)^0+(-6)*(x/2)^3)+6*(x/2)^3-9)],2>, elt<J | [4*((-1)*(x/2)^0+(-3/2)*(x/2)^1+(1)*(x/2)^2),4*(2*((-15)*(x/2)^0+(-30)*(x/2)^1)+6*(x/2)^3-9)],2>, elt<J | [4*((-1)*(x/2)^0+(1)*(x/2)^2),4*(2*((-6)*(x/2)^1)+6*(x/2)^3-9)],2>];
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
