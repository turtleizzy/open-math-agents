\\ Enumerate conjugate tangent directions attaining a hard level at slope |A| <= H.
possible_disc(D)={
  if(!D || (D%4!=0 && D%4!=1),return(0));
  my(a=valuation(D,2), b=valuation(D,3));
  (a==0 || a==2 || a==3) && b==3 && (D/27)%3==1 && issquarefree(abs(D)/27/2^a)
}

tangent_slopes(H)={
  my(discs=List(),seen=Map(),Dmax=36*H,Nmax=4*H^2);
  for(D=-Dmax,Dmax,if(possible_disc(D),listput(discs,D)));
  forstep(N=-3*(Nmax\3),Nmax,3,
    if(!N,next);
    fordiv(abs(N),s,
      if(s%3,next);
      my(t=s^2/3+N/s,f=x^3-s*x^2+t*x-N,raw=poldisc(f),compatible=0);
      if(!raw || !polisirreducible(f),next);
      for(i=1,#discs,if(raw%discs[i]==0 && issquare(raw/discs[i]),compatible=1;break));
      if(!compatible,next);
      my(n=nfinit(f),d=n.disc,alpha=Mod(x,f),v=nfalgtobasis(n,alpha));
      if(abs(d)>Dmax || !possible_disc(d) || content(v)!=1,next);
      my(row=matrix(1,3,i,j,nfelttrace(n,alpha^2*n.zk[j])),A=-N*d/content(row)^2);
      if(abs(A)>H,next);
      my(M=matkerint(row),uv=matinverseimage(M,v),b=bezout(uv[1],uv[2]));
      my(beta=nfbasistoalg(n,M*[-b[2],b[1]]~),B=nfelttrace(n,beta^3)/3);
      if(nfelttrace(n,alpha^3)!=0 || nfelttrace(n,alpha^2*beta)!=0 ||
         nfelttrace(n,alpha*beta^2)!=A,error("trace identities"));
      if(denominator(B)>1 || B%3==0,next);
      my(key=[d,abs(A),min(B%abs(A),(-B)%abs(A))]);
      if(!mapisdefined(seen,key),mapput(seen,key,[s,t,N,lift(beta)]))
    )
  );
  seen
}

list=tangent_slopes(30);
expected=[-216,6,1; -216,12,1; -135,15,5; -135,15,7];
if(Vec(list)!=vector(4,i,Vec(expected[i,])),error("unexpected slope list"));
for(i=1,4,key=Vec(expected[i,]); print([key,mapget(list,key)]))
