default(nbthreads,1);
{
my(m=425,n=114,d=4*m*n,E=ellinit([0,d^2]),K=ellrankinit(E));
if(#K[3]!=1 || bnfcertify(K[3][1])!=1,error("uncertified descent field"));
my(rank=ellrank(K),tor=elltors(E),P=[275500/49,159151600/343],T=[0,d]);
if(rank[1]!=1 || rank[2]!=1 || tor[1]!=3,error("incorrect Mordell-Weil quotient size"));
if(!ellisoncurve(E,P) || !ellisoncurve(E,T) || ellorder(E,T)!=3,error("incorrect point"));
my(lp=P[2]+d,lt=T[2]+d);
if(lp!=2^3*5^7*19^2/7^3 || lt!=2^4*3*5^2*17*19,error("incorrect cube classes"));
for(i=0,2,for(j=0,2,
  my(A=lp^i*lt^j);
  if((i || j) && valuation(A,2)%3==0 && valuation(A,5)%3==0,error("dependent classes"));
  if(valuation(A/m,2)%3==0 && valuation(A/m,17)%3==0,error("target class survives"))
));
print([K[3][1].disc,rank,tor,lp,lt])
}
quit
