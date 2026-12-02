\\ Load ../cube_fiber_114/covers.gp first. All ideals and units below
\\ use that file's unconditionally certified K = Q(cuberoot(114)).

cubeValues9() = {
  my(cubes=List());
  for(a=0,2,for(b=0,2,for(c=0,2,
    my(w=nfbasistoalg(K,[a,b,c]~));
    listput(cubes,nfalgtobasis(K,w^3)%9)
  )));
  return(Set(Vec(cubes)));
};
cube9=cubeValues9();

localAt9(beta) = {
  my(b=nfalgtobasis(K,beta)%9);
  for(i=1,#cube9,
    my(v=cube9[i]);
    if((b[1]*v[2]+b[2]*v[1]+114*b[3]*v[3]+1)%9==0 &&
       (b[1]*v[3]+b[2]*v[2]+b[3]*v[1])%9==0,return(1))
  );
  return(0);
};

fieldRow(m,detail=0) = {
  my(F=factor(m),fac=List(),count=0,supported=0,survives9=0);
  for(i=1,matsize(F)[1],
    my(r=F[i,2]%3);
    if(r,listput(fac,[F[i,1],r]))
  );
  my(ideals=divisorChoices(Vec(fac)));
  for(l=1,#ideals,
    my(I=ideals[l][1],roots=ideals[l][2],v=bnfisprincipal(K,I,1));
    if(v[1]!=[0]~,next);
    my(alpha=nfbasistoalg(K,v[2]));
    if(idealhnf(K,alpha)!=I,error("incorrect principal ideal generator"));
    for(j=0,2,for(k=0,2,
      my(beta=alpha*etaG^j*fundUnit^k, ok=1);
      count++;
      for(i=1,#roots,
        my(p=roots[i][1]);
        if(p!=2 && p!=3 && p!=19 && !compatible(p,roots[i][2],beta,j),ok=0;break)
      );
      if(!ok,next);
      supported++;
      if(detail,print("class ",roots," ",j," ",k," ",nfalgtobasis(K,beta)));
      if(localAt9(beta),survives9++)
    ))
  );
  return([m,count,supported,survives9]);
};

fixed37() = {
  my(r=fieldRow(1765570021,1));
  if(r!=[1765570021,81,1,0],error("unexpected branch counts ",r));
  for(i=1,3,
    my(z=[-7,-12,-1302][i],m=abs(114-z^3));
    if(fieldRow(m)[4]==0,error("missed known integral norm for z = ",z))
  );
  print("certified ",r);
};
