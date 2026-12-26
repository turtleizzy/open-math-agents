\\ Reproduce both ordinary class-group tests and the affine coordinates.
\\ Each bnfinit result is verified unconditionally by bnfcertify.
check(f, expectedClassGroup, expectComponent, point) = {
  my(l=17, m=(27*l^3+f)/4, K=bnfinit(x^3+2*f,1));
  my(T=ellinit([0,0,1,0,(f-1)/4]), E=ellinit([0,0,1,0,(l^3*f-1)/4]));
  my(primeList=idealprimedec(K,l), linearPrime, idealClass, isSquare);
  if(!bnfcertify(K) || K.cyc!=expectedClassGroup, error("class group"));
  if(ellrootno(T)!=1 || ellrootno(E)!=-1, error("signs"));
  linearPrime=select(P->P.f==1,primeList)[1];
  idealClass=bnfisprincipal(K,linearPrime,0);
  isSquare=(!sum(i=1,#idealClass,(K.cyc[i]%2==0)*(idealClass[i]%2)));
  if(isSquare!=expectComponent, error("ideal class"));
  if(!ellisoncurve(E,point), error("affine point"));
  my(toTriple(P)=[(9*l^3+1+2*P[2])/(2*l^2),(9*l^3-1-2*P[2])/(2*l^2),-3*P[1]/l]);
  my(a=toTriple(point), twice=toTriple(ellmul(E,point,2)));
  if(sum(i=1,3,a[i]^3)!=27*m || sum(i=1,3,twice[i]^3)!=27*m, error("level"));
  if((denominator(a)%l!=0)!=expectComponent, error("component"));
  if(denominator(twice)%(l^2)!=0, error("multiple"));
  print([m,K.cyc,idealClass,ellrank(E)[1..2],a,denominator(twice)]);
};
check(-11,[3],1,[3281/100,147179/1000]);
check(-335,[6,3],0,[418946/5329,105933120/389017]);
{
  my(l=1361,f=-11,m=(27*l^3+f)/4,a=[(9*l+1)/2,(9*l-1)/2,-21]);
  if(!isprime(l) || sum(i=1,3,a[i]^3)!=27*m, error("integral point"));
  print([m,l,a]);
}
