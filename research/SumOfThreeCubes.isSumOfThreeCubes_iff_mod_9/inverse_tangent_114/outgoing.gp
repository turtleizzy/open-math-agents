\\ All rational tangents at A/3 with a distinct third point of denominator at most twelve.
default(parisizemax,350000000);
f=-8*x^3-9060*x^2-834630*x-16470215;
g=1026*x^2+100548*x+1817046;
res=abs(polresultant(f,g));if(res!=2^3*3^15*17*19^3*199*307*2341,error("resultant"));
tag(x,p,k)=my(t=min(k,valuation(x,p)));if(t==k,return([k,0]));my(m=p^min(k-t,if(p==3,2,1)),phi=eulerphi(m));[t,lift(Mod(x/p^t,m)^(phi/gcd(phi,3)))];
form(x,y)=-8*x^3-9060*x^2*y-834630*x*y^2-16470215*y^3;
polar(x,y)=1026*x^2+100548*x*y+1817046*y^2;
cut(p,k,scale,lst)=my(m=p^k,out=Map(),v);for(i=0,m-1,v=tag(form(i,1),p,k);if((scale*polar(i,1))%p^v[1]==0,mapput(out,v,1)));forstep(j=0,m-1,p,v=tag(form(1,j),p,k);if((scale*polar(1,j))%p^v[1]==0,mapput(out,v,1)));select(t->mapisdefined(out,tag(t,p,k)),lst);
T=thueinit(f,1);
check(scale)={my(rhs=divisors(res*scale^3),rr=List(),v,u,w);
  rhs=cut(2,8,scale,rhs);rhs=cut(3,10,scale,rhs);rhs=cut(7,4,scale,rhs);rhs=cut(19,3,scale,rhs);
  if(scale==1&&rhs!=[1,1160767,13655053,2431318121],error("valuation sieve"));
  for(i=1,#rhs,v=thue(T,rhs[i]);for(j=1,#v,u=v[j][1];w=v[j][2];if(gcd(u,w)==1&&(scale*polar(u,w))%rhs[i]==0,listput(rr,[u,w,rhs[i]]))));
  if(Vec(rr)!=if(scale==4,[[-1,0,8]],[]),error("Thue result"));
  print(scale," ",#rhs," ",Vec(rr))
};
for(i=1,4,check(i));
