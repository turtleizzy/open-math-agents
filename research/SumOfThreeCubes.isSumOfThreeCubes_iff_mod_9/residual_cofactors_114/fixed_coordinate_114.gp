\\ Rank-one denominator certificate in the z=0 fiber.
default(nbthreads,1);
n=114; E=ellinit([0,0,0,0,-432*n^2]); B=ellrankinit(E);
for(i=1,#B[3],if(bnfcertify(B[3][i])!=1,error("uncertified 2-descent field")));
r=ellrank(B); T=elltors(E); if(r[1]!=1 || r[2]!=1 || T[1]!=1,error("rank or torsion"));
P=[313,5005]; a=(36*n+P[2])/(6*P[1]); b=(36*n-P[2])/(6*P[1]);
if(!ellisoncurve(E,P) || a^3+b^3!=n || lcm(denominator(a),denominator(b))!=1878,error("witness"));
{
  for(i=1,3,
    l=[2,3,31][i]; p=[5,61,97][i]; F=ellinit([0,0,0,0,-432*n^2],p);
    groupExp=ellgroup(F)[1]; pointOrd=ellorder(F,P);
    if(valuation(pointOrd,l)==0 || valuation(pointOrd,l)!=valuation(groupExp,l),error("index"));
    print([l,p,groupExp,pointOrd])
  )
}
Q=ellinit([0,0,n,0,0]);
for(i=1,2,p=[2,3][i];v=elllocalred(Q,p);if(v[2]!=4 || v[4]!=3 || v[3][1]!=1,error("local component group")));
if(ellcard(ellinit([0,0,n,0,0],313))!=279,error("good reduction at 313"));
print([a,b]);
quit
