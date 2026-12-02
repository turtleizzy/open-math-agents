\\ Exact finite window around one primitive input with a known integral output.
\\ PARI's isprime is a primality proof and is applied to every factor.
default(nbthreads,1);
{
  my(s=12204415035, u=280436106977, w=s+14, n=w^3+u^2-3*u+9);
  my(x=-17-8*s, y=22+9*s, z=-14-6*s, checked=0, window=10000);
  if(x^3+y^3+z^3!=n || (u+3)^3+(6-u)^3+(3*w)^3!=27*n,error("bad input"));
  forstep(h=-window,window,3,
    if(lift(Mod(w+h,3))!=1,error("wrong first shift"));
    my(m=abs(n-(w+h)^3), f=factor(m));
    if(m==0 || factorback(f)!=m || !vecprod(vector(matsize(f)[1],j,isprime(f[j,1]))), error("incomplete factorization"));
    my(d=divisors(f));
    for(j=1,#d,
      my(v=d[j], b=4*(m/v)-v^2, root);
      if(b<0,break);
      if(b%3==0 && issquare(b/3,&root) && (root-v)%2==0,error("output within window",h));
    );
    checked++;
  );
  print([n,w,window,checked]);
}
