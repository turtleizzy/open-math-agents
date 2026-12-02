default(nbthreads,1);

recover(m,g,h,i,j,t)={
  my(k=114*m,E=ellinit([0,0,k,0,0]));
  if(!ellisoncurve(E,g)||!ellisoncurve(E,h),error("generator coordinates"));
  my(P=elladd(E,ellmul(E,[0,0],t),elladd(E,ellmul(E,g,i),ellmul(E,h,j))));
  my(y=-P[2]/m,an=0,ad=0);
  if(!ispower(abs(numerator(y)),3,&an)||!ispower(denominator(y),3,&ad),error("cube class"));
  my(v=sign(y)*an/ad,u=-P[1]/(m*v),D=lcm(denominator(u),denominator(v)));
  if(m*u^3+v^3!=114,error("diagonal equation"));
  [D*u,D*v,D]
};
g=[-713925456/10609,-7749678237696/1092727];
h=[-1164482070/22801,-9708189070500/3442951];
p=recover(439139,g,h,11,-13,2);
if(p[1]%61 || gcd(p[3],6*61)!=1 || p[3]%7,error("local conditions"));
print(["seed for denominator coprime to six",p[1]/61,p[2],p[3]]);
m=32050371; s=[19450559,-5030122101,983874838];
step(m,u,v,d)=[u*(v^3+114*d^3),v*(-114*d^3-m*u^3),d*(m*u^3-v^3)];
for(i=1,2,s=step(m,s[1],s[2],s[3]);s=s/content(s);if(s[3]<0,s=-s));
if(s[1]%61,error("third pair has a new denominator"));
u=s[1]/61;v=21*s[2];d=21*s[3];pairs=[[3693428,-3691781],[402998,124339],[167750,397171]];
for(i=1,#pairs,a=pairs[i][1]*u;b=pairs[i][2]*u;if(a^3+b^3+v^3!=114*d^3||gcd([a,b,v,d])!=1,error("three triples")));
print(["common exact denominator for three pairs",d]);
T=thueinit(x^3+439139,1);
if(thue(T,114)!=[],error("integral binary representation found"));
print("The 439139 diagonal has no integer solution at denominator one.");
quit
