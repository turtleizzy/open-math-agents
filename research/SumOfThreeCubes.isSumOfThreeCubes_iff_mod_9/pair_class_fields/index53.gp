\\ Any irreducible pair cubic at d=-53 has this unique cubic field.
default(nbthreads,1);
{
  d=-53; D=d*(d^3-456); K=bnfinit(y^2-D,1);
  if(K.disc!=7914649 || K.cyc!=[30] || bnfcertify(K)!=1,error("quadratic field"));
  E=nfinit(x^3-x^2-480*x+3175);
  if(E.disc!=K.disc,error("cubic discriminant"));
  a=5; b=29; c=-40; g=-29; f=a*x^3+b*x^2+c*x+g;
  for(u=0,3,v=1; h=nfeltmul(E,[0,u,v]~,[0,u,v]~);
    if(u*h[3]-v*h[2]!=subst(f,x,u),error("index form")));
  t=thueinit(f,1);
  if(#thue(t,53) || #thue(t,-53),error("index 53 exists"));
  print([K.disc,K.cyc,E.zk,f,"no index 53"]);
}
