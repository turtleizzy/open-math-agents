\\ Exact PARI/GP audit. Rank bounds use rational 2-descent.
check(x,msg)=if(!x,error(msg))
b=-3*(w^2-9)/4; a=108*b;
s=(w-5)/2; g=s^2+5*s+13;
yy=-(89+69*s+6*s^2-s^3)/(3*g);zz=-(19+66*s+21*s^2+s^3)/(3*g);
check(12*b==(w^2+27)*(yy+zz),"trace abscissa")
check(36*b*(yy-zz)==(w^3-81*w)*(yy+zz),"trace ordinate")
A=[54*(w+3),54*(3-w),9*(w^2-9)];
B=[-81*(w+3)*(w+9),81*(w-9)*(w-3),27*w*(w^2-9)];
check(prod(i=1,3,X-A[i])==X^3-9*(w^2+27)*X^2+4*a^2,"abscissas")
for(i=1,3, check(B[i]^2==A[i]^3+a^2,"point");check(B[i]*(A[i]^3-8*a^2)==27*(w^3-81*w)*A[i]^3,"ordinate"))
check([B[1]-a,B[2]+a,B[3]-a]==[-972*(w+3),-972*(w-3),27*(w-3)*(w+3)^2],"descent")
for(i=0,2, my(m=2^i,r=ellrank(ellinit([0,-432*m^2])));check(r[2]==0,"rank");print("m=",m,", rank bounds ",r[1..2]))
for(i=1,2, my(p=[5,11][i]);check(polrootsmod(t^3-2,p)!=[]~,"degree-one reduction");check(ellcard(ellinit([0,-432],p))==p+1,"group size");print("p=",p,", cardinality ",p+1))
throot=Mod(t,t^3-2);
f=a0+a1*x+a2*x^2;g=-2*a2-a0*x-a1*x^2;
check(subst(g,x,throot)==-throot*subst(f,x,throot),"point at throot")
check(2*subst(deriv(f,x),x,throot)+throot^2*subst(deriv(g,x),x,throot)==-2*a1+4*a2*throot-a0*throot^2,"double root")
