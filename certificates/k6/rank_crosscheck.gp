\\ An independent PARI/GP rank and torsion calculation, without basis saturation.
models = [[0,-1,0,-65,261], [0,1,0,-1633,32963], [0,-1,0,-408,6912], [0,1,0,-1633,97763]];
for(i=1,#models, E=ellinit(models[i]); r=ellrank(E); t=elltors(E); f=polredabs(x^3+models[i][2]*x^2+models[i][4]*x+models[i][5]); cert=bnfcertify(bnfinit(f,1)); print(models[i], " rank interval = ", r[1..2], " torsion order = ", t[1], " field polynomial = ", f, " class-group certificate = ", cert); if(r[1]!=3 || r[2]!=3 || t[1]!=1 || cert!=1, error("cross-check failed")));
