\\ Reproduce the examples in Dec26StrictThree.md with gp -fq.
default(nbthreads,1);
check(D,C,S,T,j,a,b,t) = {
  my(K=bnfinit(x^3-4*D,1),p=idealprimedec(K,3),m=idealmul(K,p[1],p[2]),G=bnrinit(K,m),l=idealprimedec(K,2),H=if(#l==1,bnrinit(K,idealpow(K,l[1],2)).cyc,0),E=ellinit([0,0,0,0,-432*D^2]),P=factor(D)[,1]);
  if(!bnfcertify(K),error("certificate"));
  if(K.cyc!=C||H!=S||G.cyc!=T,error("class or ray group"));
  if(j!=sum(i=1,#P,P[i]%3==2)||ellrootno(E)!=-1,error("prime count or root number"));
  if(a^3+b^3!=D*t^3||t<1||gcd(a,t)!=1||gcd(b,t)!=1,error("pair"));
  print([D,C,S,T,j,[a,b,t]]);
};
check(7,[3],[3],[3],0,2,-1,1);
check(20,[],[],[],2,19,1,7);
check(43,[3],[3],[3],0,7,1,2);
check(61,[3],[3],[6],0,5,-4,1);
check(70,[3],0,[3],2,53,17,13);
check(97,[3],[6],[6],0,14,-5,3);
check(6973,[21,3],[21,3],[21,3],0,1727,470,91);
