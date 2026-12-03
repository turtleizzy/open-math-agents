\\ Unconditional class group and unit checks for the two marked fibers.
default(nbthreads,1);
check(m,expectedDisc,cyc,rayCyc)={
  my(K=bnfinit(x^3-4*m,1),pp=idealprimedec(K,3),modu=matid(3));
  if(bnfcertify(K)!=1 || K.disc!=expectedDisc || K.cyc!=cyc,error("ordinary group"));
  for(i=1,#pp,modu=idealmul(K,modu,pp[i]));
  if(bnrinit(K,modu).cyc!=rayCyc,error("ray group"));
  print([m,K.disc,K.cyc,rayCyc]);
};
check(7,-588,[3],[3]);
check(35,-132300,[3,3],[3,3]);
onM(m,a,b)=[12*m/(a+b),36*m*(a-b)/(a+b)];
fromM(m,P)=[(36*m+P[2])/(6*P[1]),(36*m-P[2])/(6*P[1])];
E=ellinit([0,-432*7^2]);
if(fromM(7,ellmul(E,onM(7,2,-1),4))!=[-1256/183,1265/183],error("fourth multiple"));
quit
