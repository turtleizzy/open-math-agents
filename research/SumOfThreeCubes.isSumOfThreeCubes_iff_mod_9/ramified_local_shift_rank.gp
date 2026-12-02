\\ Compare the old and locally admissible pair curves for n=21 and w=2.
default(nbthreads,1);
{
  my(old=ellinit([0,-432*13^2]), P=[52,-260]);
  if(!ellisoncurve(old,P) || ellorder(old,P)!=0,error("old point"));
  my(E=ellinit([0,-432*146^2]), K=ellrankinit(E));
  if(#K[3]!=1 || K[3][1].disc!=-15987 || bnfcertify(K[3][1])!=1,error("uncertified field"));
  my(r=ellrank(K), t=elltors(E));
  if(r!=[0,0,0,[]] || t[1]!=1,error("unexpected Mordell-Weil group"));
  print([P,ellorder(old,P),K[3][1].disc,r,t]);
}
