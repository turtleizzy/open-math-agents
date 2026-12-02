\\ Separate the two Fermat curves for 114 and its square.
default(nbthreads,1);
{
  for(i=1,2,
    d=114^i; E=ellinit([0,0,0,0,-432*d^2]); B=ellrankinit(E);
    for(j=1,#B[3],if(bnfcertify(B[3][j])!=1,error("uncertified 2-descent field")));
    r=ellrank(B); T=elltors(E);
    if(r[1]!=2-i || r[2]!=2-i || T[1]!=1,error("unexpected rank or torsion"));
    print([d,r,T])
  )
}
quit
