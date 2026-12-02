\\ PARI/GP 2.15 or later. Run with gp -q asymmetric_pell_triple.gp.
check(flag, label) = if(!flag, error(label));
monic(u) = u / pollead(u);
ff = (x^2+32*x+128)*(x^3+21*x^2+96*x+128);
check(abs(core(poldisc(ff))) != 0 && factor(abs(poldisc(ff)))[,1] == [2,3]~, "bad primes");

\\ Prove generators of the two groups of {2,3}-units up to square classes.
fields = [x^2-2, x^3+3*x-2];
nfdata = vector(2,i,bnfinit(fields[i],1));
for(i=1,2, check(bnfcertify(nfdata[i]) && nfdata[i].no == 1, "class and unit certificate"));
fundunits = [x+1, -x^2-x+1];
for(i=1,2, check(nfdata[i].fu == [Mod(fundunits[i],fields[i])], "fundamental unit"));
K = nfdata[1]; H = nfdata[2];
primegens = [[[x],[3]], [[x,1-x],[x^2+x+3]]];
{for(i=1,2, for(j=1,2,
   my(nf=nfdata[i], p=[2,3][j], above=idealprimedec(nf,p), gs=primegens[i][j]);
   check(#above == #gs, "number of primes");
   for(m=1,#gs, check(idealhnf(nf,above[m])==idealhnf(nf,gs[m]), "prime generator"))));}
rootpair = [8*x-16,-3*x^2-2*x-13];
for(i=1,2, check(lift(subst(ff,x,Mod(rootpair[i],fields[i])))==0, "root embeddings"));
pairs = [[-1,1],[x+1,1],[x,1],[3,1],[1,-1],[1,-x^2-x+1],[1,x],[1,1-x],[1,x^2+x+3]];
norms = vector(9,i,nfeltnorm(K,pairs[i][1])*nfeltnorm(H,pairs[i][2]));
B = matconcat([vector(9,i,norms[i]<0); vector(9,i,valuation(norms[i],2)%2); vector(9,i,valuation(norms[i],3)%2)]);
realhil(nf,a,b) = {my(c=nfeltsign(nf,a), d=nfeltsign(nf,b)); (-1)^sum(i=1,#c,(c[i]<0)*(d[i]<0))};
hilat(nf,a,b,ps) = prod(j=1,#ps,nfhilbert(nf,a,b,ps[j]));
{c=-27; check(subst(ff,x,c)>0,"real point");
B=matconcat([B;vector(9,i,(1-realhil(K,pairs[i][1],c-rootpair[1])*realhil(H,pairs[i][2],c-rootpair[2]))/2)]);}
{for(i=1,3,my(c=[-64,-60,-52][i],d=subst(ff,x,c));
  check(d && valuation(d,2)%2==0 && Mod(d/2^valuation(d,2),8)==1,"2-adic point");
  B=matconcat([B;vector(9,i,(1-hilat(K,pairs[i][1],c-rootpair[1],idealprimedec(K,2))*hilat(H,pairs[i][2],c-rootpair[2],idealprimedec(H,2)))/2)]));}
expected = [0,1,1,0,1,0,0,0,0; 0,0,1,0,0,0,1,1,0; 0,0,0,0,0,0,0,0,1; 1,0,0,0,1,0,0,0,0; 0,0,0,1,0,0,0,0,1; 0,1,1,0,0,1,1,1,1; 0,0,1,0,0,0,0,1,0];
check(B==expected && matrank(Mod(1,2)*B)==7,"rank bound");

\\ Exact rational Mumford arithmetic in the odd model T=x.
f=-(2*x^2-4*x+1)*(32*x^3-42*x^2+12*x-1);
reduced(u,v)={my(t);v=v%u;while(poldegree(u)>2,t=monic((f-v^2)\u);u=t;v=(-v)%u);[u,v];}
doublediv(P)={my(u=P[1],v=P[2],h);h=lift(Mod((f-v^2)\u,u)/Mod(2*v,u));reduced(u^2,v+u*h);}
adddiv(P,Q)={my(u=P[1],v=P[2],w=Q[1],z=Q[2],h);h=lift(Mod(z-v,w)/Mod(u,w));reduced(u*w,v+u*h);}
Q=[x-1,1]; R=[x-1/4,1/8]; D0=adddiv(Q,R); D1=D0;
doubles=vector(7);doubles[1]=Q;for(i=2,7,doubles[i]=doublediv(doubles[i-1]));
for(i=1,7,if(bittest(84,i-1),D1=adddiv(D1,doubles[i])));
check(lift(Mod(1,49)*D0)==[x^2+11*x+37,42*x+8],"D0 modulo 49");
check(lift(Mod(1,49)*D1)==[x^2+32*x+30,21*x+1],"D0+84Q modulo 49");
check(Mod(37-1/4,49)==0 && Mod(subst(D1[1],x,15),49)==0 && Mod(subst(D1[1],x,2),49)==0,"lifted roots");
dv=vector(2,i,lift(Mod(([15,2][i]-[1,1/4][i])/7,7)));
check(dv==[2,2],"first-order root shifts");
a=lift(Mod(dv[1]/2+4*dv[2],7));b=lift(Mod(dv[1]/2+dv[2],7));
check([a,b]==[2,3],"logarithm direction");

\\ Admissible residue disks when the cubic ratio is a cube.
d=x^3-9*x^2+21*x-1;
g=(x+1)*(x^2-2*x-1)*d;
num=(x+1)*(x^2-4*x+1)*8;
sq=Set(vector(7,i,lift(Mod(i-1,7)^2))); cu=Set(vector(7,i,lift(Mod(i-1,7)^3)));
disks=List();
{for(i=0,6,
  my(z=Mod(i,7),w=subst(d,x,z));
  if(setsearch(sq,lift(subst(g,x,z))) && (!w || setsearch(cu,lift(subst(num,x,z)/w))),listput(disks,i)));}
check(Vec(disks)==[0,3,6],"finite residue disks");
check(vector(3,i,lift(Mod(b-a*[0,1,2][i],7)))==[3,1,6] && a%7,"unit differentials");
print("Verified rank bound, exact Jacobian multiple, and all seven Chabauty disks.");
quit
