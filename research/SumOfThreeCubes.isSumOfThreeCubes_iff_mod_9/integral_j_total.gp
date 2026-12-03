\\ Exact rank intervals, torsion and field certificates on the 12 sum planes.
default(nbthreads,1);
default(parisizemax,800000000);
{
  my(rows=[[1,7,49,0,3],[-1,13,169,0,3],[3,5,25,0,3],
    [9,3,9,1,3],[-9,3,-9,0,3],[27,3,15,0,6],
    [81,3,21,0,3],[-81,3,39,0,3],[243,15,3075,1,3],
    [-243,3,30,0,3],[729,21,8967,1,3],[-729,39,61347,1,3]]);
  my(expected=setminus(Set(concat(divisors(729),-divisors(729))),[-27,-3]));
  if(Set(vector(#rows,i,rows[i][1]))!=expected,error("parameter list"));
  for(i=1,#rows,
    my(t=rows[i][1],s=rows[i][2],n=rows[i][3],ratio=(t+3)/(t+27));
    if(n!=ratio*s^3,error("normalized ratio"));
    forprime(p=2,s,if(s%p==0 && denominator(ratio*(s/p)^3)==1,error("nonminimal total")));
    my(E=ellinit([2*s,0,(s^3-n)/3,0,0]),B=ellrankinit(E));
    for(j=1,#B[3],
      my(F=B[3][j],C=if(type(F[1])=="t_POL",bnfinit(F.pol,1),F));
      if(bnfcertify(C)!=1,error("uncertified descent field"))
    );
    my(r=ellrank(B),tors=elltors(E)[1]);
    if(E.j!=(t+3)^3*(t+27)/t || r[1]!=rows[i][4] || r[2]!=rows[i][4] ||
      tors!=rows[i][5],error("group mismatch"));
    print([t,s,n,E.j,r[1],r[2],tors])
  )
}
quit
