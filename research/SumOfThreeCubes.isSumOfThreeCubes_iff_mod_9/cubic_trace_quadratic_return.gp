\\ An ordinary triple of target 3*k whose reduced denominator is prime to 3.
\\ Call returned(k) for k prime to 3. Output size increases with v_3(k-e).
del=Mod(x,x^2+6);
cubeSum(z)=sum(i=1,3,z[i]^3);
returned(k)={
  my(e=if(k%3==1,1,-1),d=k-e);
  if(k%3==0,error("k must be a 3-adic unit"));
  if(d==0,return([e,e,e]));
  my(D=3^valuation(d,3),S=k+2*e,K=(S^3-3*k)/3,
     g=2*e+d*del/6,h=2*e-d*del/6,Q=[S-g^2/h,S-h^2/g,S-K/(g*h)]);
  my(E=ellinit([0,2]),M=ellmul(E,[-1,1],D),m=-1/M[1],c=M[1]/M[2]);
  forstep(sign=-1,1,2,
    my(b=sign*c,V=[1+del*m*b,-del*b,-1+del*m*b],
       H=sum(i=1,3,Q[i]*V[i]^2),J=sum(i=1,3,Q[i]^2*V[i]),R=Q-J/H*V,
       a=vector(3,i,polcoeff(lift(R[i]),0,x)),
       W=vector(3,i,polcoeff(lift(R[i]),1,x)/D));
    if(valuation(cubeSum(W),3)==1,
       my(Z=a-3*sum(i=1,3,a[i]*W[i]^2)/cubeSum(W)*W);
       if(cubeSum(Z)!=3*k || denominator(Z)%3==0,error("return failed"));
       return(Z)));
  error("neither sign passed");
}
testReturn()={
  for(k=-28,28,if(k%3,returned(k)));
  my(T=thueinit(x^3+2,1),Dlist=[1,2,3,6],
     sols=[ [[-1,1],[1,0]], [[0,1]], [[-5,4],[1,1]], [[2,-1]] ]);
  for(i=1,4,if(thue(T,Dlist[i])!=sols[i],error("Thue lists")));
  my(cases=[[-2,227,57],[-5,227,114],[-170,241,86]]);
  for(j=1,#cases,
    my(k=cases[j][1],p=cases[j][2],roots=polrootsmod(x^3+3*x+2,p),
       S=k+2,K=(S^3-3*k)/3,a=S-1-(k-1)*(roots[1]^2+roots[1]+4)/6,
       b=S-1-(k-1)*(roots[2]^2+roots[2]+4)/6,E=ellinit([2*S,0,K,0,0],p));
    if(#roots!=3 || E.disc==0 || ellorder(E,[-a*b,a^2*b])!=cases[j][3],
       error("specialized torsion check")));
  my(E10=ellinit([24,0,566,0,0]));
  if(ellrank(E10)[1..2]!=[0,0] || elltors(E10)[1]!=3,error("rank at k=10"));
  print("all checks passed");
}
testReturn();
