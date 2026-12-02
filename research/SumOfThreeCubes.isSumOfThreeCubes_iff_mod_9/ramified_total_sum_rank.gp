\\ Unconditional descent on the fixed-total-sum elliptic curve for n=114.
default(nbthreads,1);
default(parisizemax,800000000);
{
  my(n=114,s=-306,K=(s^3-n)/3,E=ellinit([2*s,0,K,0,0]),B=ellrankinit(E));
  if(#B[3]!=1 || B[3][1].disc!=-7601898775395 || bnfcertify(B[3][1])!=1,error("field certification"));
  my(r=ellrank(B),t=elltors(E));
  if(r!=[0,0,2,[]] || t[1]!=3,error("Mordell-Weil group"));
  print([K,r,t,B[3][1].disc]);
}
