\\ Exact polynomial Hecke compositions and independent CM checks.
default(nbthreads,1);default(parisizemax,200000000);
P=polmodular(2);Q=polmodular(3);
if(subst(P,x,0)!=(y-54000)^3 || subst(Q,x,0)!=y*(y+12288000)^3,error("prime specialization"));
f2=subst(P,x,0);
compose(F,G)=polresultant(subst(F,y,x),G,x);
exactdiv(F,G)={my(V=divrem(F,G));if(V[2],error("inexact polynomial division"));V[1]};
f4=exactdiv(compose(f2,P),y^3);
f6=compose(f2,Q);
f12=compose(f4,Q);
f18=exactdiv(compose(f6,Q),f2^4);
H(f)=subst(polclass(-3*f^2),x,y);
if(f2!=H(2)^3 || f4!=H(4)^3 || f6!=(H(2)*H(6))^3 || f12!=(H(4)*H(12))^3 || f18!=(H(6)*H(18))^3,error("class polynomial mismatch"));
N=[2,4,6,12,18];F=[f2,f4,f6,f12,f18];
expected=[[2,12;3,9;5,9],[2,12;3,27;5,18;11,9],[2,48;3,18;5,36;11,18;17,9],[2,48;3,45;5,72;11,27;17,18;23,18;29,18],[2,144;3,18;5,108;11,54;17,36;23,18;29,9;41,18;47,18;53,9]];
for(i=1,#N,c=subst(F[i],y,0);if(sign(c)!=if(i==1,-1,1) || abs(c)!=factorback(expected[i]) || !vecprod(apply(isprime,Vec(expected[i][,1]))),error("factorization"));print([N[i],sign(c),expected[i]]));quit
