\\ Return over the integers localized away from both 2 and 3, for odd 3-units.
\\ The free integer t varies the Fermat direction while preserving both places.
del=Mod(x,x^2+6);
cubes(z)=sum(i=1,3,z[i]^3);
traceSeed(k,t=0)={
  if(k%3==0,error("k must be a 3-adic unit"));
  my(e=if(k%3==1,1,-1),d=k-e);
  if(d==0,return([e,e,e]));
  my(D=3^valuation(d,3),b=valuation(d,2),j=D*2^max(0,b-1)*(1+6*t),
     S=k+2*e,K=(S^3-3*k)/3,g=2*e+d*del/6,h=2*e-d*del/6,
     Q=[S-g^2/h,S-h^2/g,S-K/(g*h)],
     A=polcoeff(lift(Q[1]),0,x),U=polcoeff(lift(Q[1]),1,x),
     P=ellmul(ellinit([0,2]),[-1,1],j),m=-1/P[1],c=P[1]/P[2]);
  if(valuation(U+A*c/2,3)==valuation(d,3),c=-c);
  my(V=[1+del*m*c,-del*c,-1+del*m*c],H=sum(i=1,3,Q[i]*V[i]^2),
     J=sum(i=1,3,Q[i]^2*V[i]),R=Q-J/H*V,
     r=vector(3,i,polcoeff(lift(R[i]),0,x)),
     W=vector(3,i,polcoeff(lift(R[i]),1,x)/D),
     Z=r-3*sum(i=1,3,r[i]*W[i]^2)/cubes(W)*W);
  if(cubes(Z)!=3*k || denominator(Z)%3==0 || (k%2 && denominator(Z)%2==0),error("return failed"));
  Z;
}
richmond(n,r)={
  my(u=n/(9*r^3),D=u^2-u+1);
  r*[(3*u-1-u^3)/D,3*u*(1-u)/D,1+u];
}
ordinary(P,Q)={
  my(v=Q-P);
  P+3*sum(i=1,3,P[i]^2*v[i])/cubes(v)*v;
}
returnedSix(k,t=0)={
  if(k%3==0,error("k must be a 3-adic unit"));
  my(h=valuation(k,2)\3,s=2^h,k0=k/s^3,A=traceSeed(k0,t));
  if(denominator(A)%2==0,A=ordinary(A,richmond(3*k0,1)));
  A=s*A;
  if(cubes(A)!=3*k || gcd(denominator(A),6)!=1,error("mixed chord failure"));
  A;
}
clearSet(k,primes)={
  my(A=returnedSix(k),m=6,n=3*k);
  for(i=1,#primes,
    my(p=primes[i]);
    if(!isprime(p),error("input must consist of primes"));
    if(m%p==0,next);
    if(denominator(A)%p==0,
      my(success=0,j=0);
      while(!success,j++;
        forstep(sign=-1,1,2,
          my(B=richmond(n,sign+p/m^j));
          if(denominator(B)%p==0,next);
          for(l=0,5,my(v=numtoperm(3,l),Q=vector(3,i,B[v[i]]),W=Q-A);
            if(cubes(W)==0,next);
            my(C=ordinary(A,Q));
            if(gcd(denominator(C),m*p)==1,A=C;success=1;break(2))))));
    m=m*p);
  if(cubes(A)!=n || gcd(denominator(A),m)!=1,error("finite set failed"));
  A;
}
rawReduction(k,p)={
  my(e=if(k%3==1,1,-1),d=k-e,j=3^valuation(d,3)*2^(valuation(d,2)-1),
     S=k+2*e,K=(S^3-3*k)/3,g=2*e+d*del/6,h=2*e-d*del/6,
     Q=[S-g^2/h,S-h^2/g,S-K/(g*h)],
     A=polcoeff(lift(Q[1]),0,x),U=polcoeff(lift(Q[1]),1,x),
     M=ellmul(ellinit([0,2]),[-1,1],j),
     sf=if(valuation(U+A*M[1]/M[2]/2,3)==valuation(d,3),-1,1),
     w=Mod(x,Mod(1,p)*(x^2+6)),q=vector(3,i,subst(lift(Q[i]),x,w)),
     E=ellinit([0,2],p),P=ellmul(E,[-1,1],j),
     V=[P[2]-sf*w,-sf*w*P[1],-P[2]-sf*w],
     H=sum(i=1,3,q[i]*V[i]^2),J=sum(i=1,3,q[i]^2*V[i]),
     Hbar=subst(lift(H),x,-w),T=lift(H*Hbar),
     R=vector(3,i,(q[i]*H-J*V[i])*Hbar),
     a=vector(3,i,polcoeff(lift(R[i]),0,x)),
     b=vector(3,i,polcoeff(lift(R[i]),1,x)),F=cubes(b),
     N=F*a-3*sum(i=1,3,a[i]*b[i]^2)*b);
  [sf,ellorder(E,ellmul(E,[-1,1],6*j)),lift(T*F),lift(N)];
}
testSix()={
  for(k=-26,26,if(k%3,returnedSix(k)));
  my(A=returnedSix(7,0),B=returnedSix(7,1));
  if(valuation(denominator(A),1327)!=1 || denominator(B)%1327==0,error("moving prime"));
  if(rawReduction(7,1009)!=[-1,1,0,[0,769,240]],error("fixed 1009 pole"));
  my(C=clearSet(7,[5,7,1009,1327]));
  if(gcd(denominator(C),6*5*7*1009*1327)!=1,error("finite set"));
  print("simultaneous and finite-set returns verified");
}
testSix();
