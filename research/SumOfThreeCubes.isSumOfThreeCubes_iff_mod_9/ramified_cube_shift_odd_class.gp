\\ Run with gp -fq ramified_cube_shift_odd_class.gp (tested with PARI 2.15.4).
\\ Every ordinary class group and unit group used by bnrinit is certified by bnfcertify.
default(nbthreads,1);

check(n,z,m,a,b,d,expectedDisc,expectedClass,expectedRay) = {
  my(K=bnfinit(x^3-4*m,1), primes=idealprimedec(K,3), modulus=matid(3));
  if(bnfcertify(K)!=1,error("ordinary class group or units uncertified"));
  if(K.disc!=expectedDisc || K.cyc!=expectedClass,error("ordinary invariants"));
  for(i=1,#primes,modulus=idealmul(K,modulus,primes[i]));
  my(ray=bnrinit(K,modulus),E=ellinit([0,0,m,0,0]));
  if(ray.cyc!=expectedRay || ray.no%2!=1,error("ray group"));
  if(ellrootno(E)!=-1 || !issquarefree(m) || m%2!=1,error("rank hypotheses"));
  if(a^3+b^3!=m*d^3 || m+z^3!=n || gcd(gcd(a,b),d)!=1,error("representation"));
  print([n,z,m,K.disc,K.cyc,ray.cyc,a/d,b/d]);
};

check(42,-1,43,7,1,2,-22188,[3],[3]);
check(204,-1,205,8191,-6551,1094,-504300,[3],[3]);
check(78,-3,105,4033,3527,1014,-1190700,[3,3],[3,3]);
\\ The stronger test has an even ray group. The order of the image of I
\\ in its invariant-factor decomposition is independent of the generator basis.
check_split_quotient() = {
  my(m=1105,K=bnfinit(x^3-4*1105,1),places,modulus,R,c,I,e,index);
  if(bnfcertify(K)!=1 || K.cyc!=[3,3],error("uncertified ordinary group"));
  places=idealprimedec(K,3);
  modulus=idealmul(K,places[1],places[2]);
  R=bnrinit(K,modulus);
  c=2+3*(((m-7)/9)%3);
  I=idealdiv(K,idealhnf(K,c+x^2),modulus);
  if(idealnorm(K,I)!=(c^3+16*m^2)/9 || idealnorm(K,I)%3==0,error("auxiliary ideal"));
  e=bnrisprincipal(R,I,0);
  index=R.no/lcm(vector(#e,i,R.cyc[i]/gcd(R.cyc[i],e[i])));
  if(c!=8 || R.cyc!=[6,3] || index!=3,error("ray quotient"));
  if(11493451^3-9345331^3!=m*859698^3 || m-10^3!=105,error("mixed triple"));
  print([105,-10,m,K.disc,K.cyc,R.cyc,c,idealnorm(K,I),e,index]);
};
check_split_quotient();
quit
