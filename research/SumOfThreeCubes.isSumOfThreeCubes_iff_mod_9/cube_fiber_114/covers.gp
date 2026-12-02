\\ PARI/GP 2.15.4. The driver appends the input rows and the runcheck call.
default(nbthreads,1);
K=bnfinit(x^3-114);
if(K.zk!=[1,x,x^2] || K.cyc!=[3] || bnfcertify(K)!=1,error("uncertified field"));
G=K.gen[1];
if(idealnorm(K,G)!=5,error("unexpected class generator"));
G3=idealpow(K,G,3);
etaG=nfbasistoalg(K,bnfisprincipal(K,G3,1)[2]);
if(idealhnf(K,etaG)!=G3,error("incorrect generator for the cubed ideal"));
fundUnit=K.fu[1];

\\ A prime of residue degree one is selected for each nonzero valuation mod 3.
divisorChoices(row) = {
  my(ideals=[[idealhnf(K,1),[]]]);
  for(j=1,#row,
    my(p=row[j][1],v=row[j][2],pr=idealprimedec(K,p),out=List());
    if(!isprime(p) || (v!=1 && v!=2),error("invalid prime exponent"));
    for(h=1,#pr,
      if(pr[h].f!=1,next);
      my(P=idealpow(K,pr[h],v),t=nfmodprlift(K,nfmodpr(K,x,pr[h]),pr[h]));
      if(type(t)!="t_INT" || (t^3-114)%p,error("incorrect degree-one residue"));
      for(l=1,#ideals,
        listput(out,[idealmul(K,P,ideals[l][1]),concat(ideals[l][2],[[p,t%p]])])
      )
    );
    ideals=Vec(out)
  );
  return(ideals);
};

\\ The prescribed integer c reduces to root at the chosen prime of K.
\\ U is integral outside the support of G; nonzero unit ratios must be cubes.
compatible(q,root,beta,j) = {
  my(pr=idealprimedec(K,q));
  for(h=1,#pr,
    my(P=pr[h],X=nfmodpr(K,root-x,P),B=nfmodpr(K,beta,P));
    if(B==0,
      if(X!=0 && (q!=5 || j==0),return(0)),
      if(X!=0,
        my(ord=q^P.f-1);
        if(ord%3==0 && (X/B)^(ord/3)!=1,return(0))
      )
    )
  );
  return(1);
};

runcheck(rows) = {
  my(candidates=0,branches=0,live=0,controls=0);
  for(i=1,#rows,
    my(a=rows[i][1],b=rows[i][2],fac=rows[i][3],witness=rows[i][4]);
    my(ideals=divisorChoices(fac),hits=0,nbranches=0);
    for(l=1,#ideals,
      my(I=ideals[l][1],roots=ideals[l][2],V=bnfisprincipal(K,I,1));
      if(V[1]!=[0]~,next);
      my(alpha=nfbasistoalg(K,V[2]));
      if(idealhnf(K,alpha)!=I,error("invalid principal generator"));
      for(j=0,2,for(u=0,2,
        my(beta=alpha*etaG^j*fundUnit^u,allowed=1);
        nbranches++;
        for(t=1,#roots,
          my(q=roots[t][1],r=roots[t][2]);
          if(witness && witness%q!=r,allowed=0;break);
          if(q==2 || q==3 || q==19,next);
          if(!compatible(q,r,beta,j),allowed=0;break)
        );
        if(allowed,hits++)
      ))
    );
    if(witness,
      if(!hits,error("positive control lost",witness));
      controls++,
      candidates++;branches+=nbranches;live+=hits;
      if(hits,print("SURVIVES ",[a,b,hits]))
    )
  );
  print("DONE ",[candidates,branches,live,controls]);
};
