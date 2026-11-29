// Magma V2.30-1. The fourth return value verifies saturation at every prime.
SetSeed(677);
searchBound := map< PowerStructure(RngOrd) -> Integers() |
                    order :-> Max(2, BachBound(order) div 10) >;
proofBound := map< PowerStructure(RngOrd) -> Integers() |
                   order :-> MinkowskiBound(order) >;
SetClassGroupBoundMaps(searchBound, proofBound);
models := [[0,-1,0,-65,261], [0,1,0,-1633,32963],
           [0,-1,0,-408,6912], [0,1,0,-1633,97763]];
expected := [
    [[-7,-18,1], [13,38,1], [5,6,1]],
    [[-1,-186,1], [23,90,1], [158,1935,1]],
    [[-24,-48,1], [-276/25,12468/125,1], [-18,-90,1]],
    [[221/4,3387/8,1], [14,279,1], [383,-7470,1]]
];
for i in [1..#models] do
    E := EllipticCurve(models[i]);
    G, phi, exactRank, full := MordellWeilGroup(E);
    assert exactRank and full;
    assert Invariants(G) eq [0,0,0];
    points := [E!p : p in expected[i]];
    generators := [phi(G.j) : j in [1..3]];
    rows := [];
    for P in points do
        coords := [[a,b,c] : a,b,c in [-3..3] |
            a*generators[1] + b*generators[2] + c*generators[3] eq P];
        assert #coords eq 1;
        Append(~rows, coords[1]);
    end for;
    change := Matrix(Integers(), rows);
    assert Abs(Determinant(change)) eq 1;
    print models[i], Invariants(G), exactRank, full;
    print [Eltseq(P) : P in points];
    print Determinant(change);
end for;
