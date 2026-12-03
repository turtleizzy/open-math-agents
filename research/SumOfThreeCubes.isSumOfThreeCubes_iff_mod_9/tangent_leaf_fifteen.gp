\\ Exact two-descent on both contact quotients at level 15.
default(nbthreads,1);
default(parisizemax,400000000);
certify(a,b,expected,disc)={
  my(N=2*a^3+b^3);
  my(f=-a*x^3-3*b*x*y^2+3*N*x+2*a*y^3-2*a*N);
  if(subst(subst(f,x,2*a),y,b)!=0,error("marked point"));
  my(E=ellminimalmodel(ellinit(ellfromeqn(f))));
  if(E[1..5]!=expected || E.disc!=disc,error("quotient model"));
  my(B=ellrankinit(E));
  if(#B[3]!=1 || B[3][1].disc!=-6075 || bnfcertify(B[3][1])!=1,error("field certification"));
  my(r=ellrank(B),t=elltors(E));
  if(r!=[0,0,0,[]] || t[1]!=1,error("Mordell-Weil group"));
  print([E[1..5],B[3][1].disc,r,t]);
};
certify(29,-37,[1,-1,1,-12994805,243880519897],-25553245821553680921967500);
certify(2,-1,[1,-1,1,-380,21547],-195304567500);
