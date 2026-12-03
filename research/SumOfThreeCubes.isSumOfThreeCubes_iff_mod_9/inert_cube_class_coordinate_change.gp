default(nbthreads,1);
check(m,disc,cyc)={my(K=bnfinit(x^3-4*m,1),pp=idealprimedec(K,3),modu=matid(3));if(bnfcertify(K)!=1 || K.disc!=disc || K.cyc!=cyc,error("ordinary group"));for(i=1,#pp,modu=idealmul(K,modu,pp[i]));if(bnrinit(K,modu).cyc!=cyc,error("ray group"));};
check(36043,-15589174188,[3,3,3]);
check(13147,-2074123308,[3]);
if(!issquarefree(36043) || !issquarefree(13147),error("squarefree"));
Z=3*x^2+1-t^2+6*t*x;V=1-t^2-3*x^2-6*x;
N=Z^3+t*V^3;
if(poldisc(N,x)!= -2^30*3^21*t^4*(t-1)^16*(t+1)^16,error("sextic discriminant"));
if(thue(thueinit(x^3+36043,1),6612949176)!=[[851,55],[1877,1]],error("complete fixed-target coordinate list"));
print("Both ray groups, the complete Thue coordinate list and the exact sextic discriminant verified.");quit
