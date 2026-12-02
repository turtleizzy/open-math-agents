default(parisizemax,256000000);
D=114-260^3;
E=ellinit([0,0,0,0,-432*D^2]);
mord(a,b,d)=[12*D*d/(a+b),36*D*(a-b)/(a+b)];
P=mord(379537285799,-380147668081,246795763);
Q=mord(1990673378967049,-2072151266446231,3857441872113);
fromM(R)=[(36*D+R[2])/(6*R[1]),(36*D-R[2])/(6*R[1])];
check(ok,msg)=if(!ok,error(msg));
coeff=[[0,1],[1,0],[1,-40],[1,-39],[1,-38],[1,-36],[1,-32],[1,-30],[1,-26],[1,-24],[1,-20],[1,-18],[1,-12],[1,-8],[1,-2],[1,6],[1,10],[1,12],[1,16],[1,24],[1,30],[1,34],[5,-36],[5,-24],[5,-22],[5,-6],[5,-4],[5,6],[5,8],[5,32],[5,36],[7,-38],[7,-36],[7,-32],[7,-30],[7,-20],[7,-18],[7,-12],[7,-6],[7,-2],[7,4],[7,22],[7,24],[7,30],[7,34],[7,40],[11,-40],[11,-34],[11,-30],[11,-18],[11,-16],[11,6],[11,24],[11,30],[13,-32],[13,-30],[13,-24],[13,-18],[13,-12],[13,10],[13,12],[13,36],[13,40],[17,-36],[17,-10],[17,-6],[17,12],[17,18],[23,-10],[23,-4],[23,6],[23,8],[23,26],[23,32],[23,36],[25,-36],[25,-32],[25,6],[25,12],[25,24],[25,34],[29,-30],[29,-24],[29,-22],[29,-16],[29,-4],[29,2],[29,6],[29,18],[29,24],[29,30],[29,32],[29,38],[31,-8],[31,6],[31,12],[31,30],[31,40],[35,-36],[35,-34],[35,-24],[35,-18],[35,18],[35,26],[35,38],[37,-38],[37,-20],[37,-8],[37,-6],[37,12],[37,24]];
{
total=1;
for(i=1,#coeff,
  m=coeff[i][1]; n=coeff[i][2];
  R=elladd(E,ellmul(E,P,m),ellmul(E,Q,n)); A=fromM(R);
  check(A[1]^3+A[2]^3==D,"wrong cube sum");
  d=denominator(A[1]);
  check(d==denominator(A[2]) && d>1,"bad denominator");
  check(gcd(d,total)==1,"overlapping denominators");
  total*=d
);
print(#coeff," points with pairwise coprime denominators.");
T=fromM(elladd(E,P,ellmul(E,Q,12))); den=denominator(T[1]);
forprime(q=2,1200000,check(den%q!=0,"small prime in P+12Q"));
print("P+12Q avoids every prime below 1200000.");
T=fromM(Q); par=[-T[1]*T[2],-T[1]^3]; ps=[79,3123997]; ords=[14,260092];
for(i=1,2,p=ps[i]; ep=ellinit([0,0,D,0,0],p);
  check(isprime(p) && ellorder(ep,par)==ords[i],"wrong finite reduction order"));
check(prod(i=1,2,ps[i])==denominator(fromM(P)[1]),"wrong support of P");
print("Reduction orders of Q at the two denominator primes of P: ",ords);
T=fromM(P); ep=ellinit([0,0,D,0,0],647);
check(denominator(fromM(Q)[1])%647==0 && ellorder(ep,[-T[1]*T[2],-T[1]^3])==216,"independence witness at 647");
print("The reduction of P at 647 has order 216.");
}
