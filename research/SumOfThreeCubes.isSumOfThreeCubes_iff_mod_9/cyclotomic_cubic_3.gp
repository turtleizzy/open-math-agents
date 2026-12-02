\\ Exact checks in the local degree-nine compositum at 3.
check(h,s)=if(!h,error(s));
v=polcompositum(x^3-114,x^3-3*x+1,1)[1]; nf=nfinit(v[1]);btheta=v[2];beta0=v[3];
pr=idealprimedec(nf,3);check(#pr==1 && pr[1].e==9 && pr[1].f==1,"wrong local degree");
val(q)=idealval(nf,q,pr[1]);
delta0=1+beta0;bb=btheta/delta0-1;pi=delta0/bb;
conjdel=beta0^2-1;conjpi=conjdel/(btheta/conjdel-1);
check((conjdel-1)^3-3*(conjdel-1)+1==0 && conjdel!=delta0,"wrong automorphism");
check([val(btheta),val(delta0),val(bb),val(pi),val(conjpi-pi)]==[3,3,2,1,2],"wrong ramification break");
check(val(bb^3-delta0^2+39)>=11,"expansion of b");
check(val(delta0-pi^3-pi^6)>=7,"expansion of delta");
check(val(btheta-pi^3-pi^5-pi^6)>=7,"expansion of btheta");
check(val(3/pi^9+1)>=6,"expansion of 3");
print("local degrees and ramification, btheta and 3 expansions verified");
