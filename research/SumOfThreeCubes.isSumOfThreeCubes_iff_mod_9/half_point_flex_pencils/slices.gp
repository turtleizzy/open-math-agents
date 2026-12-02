\\ Complete signed-divisor search on flex planes through P/2.
\\ Set maxSlope or supply knownPlanes as rows [i,a,b,c,pairSum,pointDenominator].
if(type(maxSlope)!="t_INT",maxSlope=100);
P=[55956937,-14232281,-55648340];
planes=0; blocked=0; factored=0; cand=0; maxCoord=0; maxD=0; hits=0;
fiber(i,a,b,c,known)={
  my(K=abs(114*b^3-c^3),split=gcd(K,abs(known)),f1=factor(split),f2=factor(K/split));
  if(factorback(f1)*factorback(f2)!=K,error("factor product"));
  for(j=1,matsize(f1)[1],if(!isprime(f1[j,1]),error("factor not prime")));
  for(j=1,matsize(f2)[1],if(!isprime(f2[j,1]),error("factor not prime")));
  my(ps=Set(concat(Vec(f1[,1]),Vec(f2[,1]))),f=matrix(#ps,2,ii,jj,if(jj==1,ps[ii],valuation(K,ps[ii]))));
  if(factorback(f)!=K,error("incorrect factorization"));
  factored++;
  my(ds=divisors(f));
  for(j=1,#ds,forstep(sign=-1,1,2,
    my(ss=sign*ds[j],num=c-a*ss);
    if((ss-1)%3 || num%b,next);
    my(x=num/b);
    if((x+1)%3,next);
    my(top=4*(114-x^3)-ss^3,den=3*ss);
    if(top*den<0 || top%den,next);
    my(delta=top/den,t);
    cand++;maxCoord=max(maxCoord,abs(x));maxD=max(maxD,abs(ss));
    if(issquare(delta,&t) && (t-ss)%2==0,
      my(y=(ss+t)/2,z=(ss-t)/2);
      if(x^3+y^3+z^3!=114,error("surface"));
      hits++;print("Witness ",[i,a,b,c,x,y,z]);
    )
  ))
};
{
if(type(knownPlanes)=="t_VEC",
  for(z=1,#knownPlanes,
    my(row=knownPlanes[z],i=row[1],a=row[2],b=row[3],c=row[4]);
    if(a*(vecsum(P)-P[i])+b*P[i]!=2*c,error("plane"));
    planes++;fiber(i,a,b,c,(vecsum(P)-P[i])*row[5])
  ),
  for(i=1,3,
    my(A=P[i],S=vecsum(P)-A);
    for(b=1,maxSlope,
      for(a=-maxSlope,maxSlope,
        if(gcd(a,b)!=1,next);
        planes++;
        my(C2=a*S+b*A);
        if(C2%2,blocked++;next);
        my(c=C2/2);
        if(b%2==0 || c%2,blocked++;next);
        fiber(i,a,b,c,S)
      )
    )
  )
)
}
print("Oriented planes, blocked, factored, nonnegative integral square tests, max |x| tested, max |s| tested, hits: ",[planes,blocked,factored,cand,maxCoord,maxD,hits]);
