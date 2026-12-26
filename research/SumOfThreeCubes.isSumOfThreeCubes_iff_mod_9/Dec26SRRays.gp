\\ Use PARI/GP 2.15 or later with gp -fq Dec26SRRays.gp.
default(nbthreads,1);
rank2(G)=sum(i=1,#G.cyc,(G.cyc[i]%2==0));
inert(D)={my(a=factor(D)[,1]);sum(i=1,#a,a[i]%3==2)};
cubefreecore(D)={my(a=factor(D));prod(i=1,matsize(a)[1],a[i,1]^(a[i,2]%3))};

rays(D)={
  my(K=bnfinit(x^3-4*D,1),p=idealprimedec(K,2),q=idealprimedec(K,3),r,s,t,b,m,j,d,z);
  if (D==2||D!=cubefreecore(D)||!setsearch([2,7],D%9),error("bad D"));
  if (bnfcertify(K)!=1,error("class group or units not certified"));
  r=rank2(K);
  t=rank2(bnrinit(K,idealmul(K,q[1],q[2])));
  if (#p==1, s=rank2(bnrinit(K,idealpow(K,p[1],2))),
    b=bnrinit(K,4);
    m=bnrisprincipal(b,idealhnf(K,3+x),0);
    s=rank2(b)-(sum(i=1,#b.cyc,(b.cyc[i]%2==0)*(m[i]%2))>0)
  );
  if (s<r||t<s||t>r+1,error("impossible rays"));
  j=inert(D); d=s+((s-j)%2==0);
  [j,r,s,t,d]
};

test(D,W,W2)={
  my(G=cubefreecore(4*D^2));
  if (rays(D)!=W||rays(G)!=W2,error("ray calculation"));
  print([D,W,G,W2]);
};

test(7,[0,0,0,0,1],[1,0,0,0,0]);
test(20,[2,0,0,0,1],[1,0,0,0,0]);
test(34,[2,0,0,1,1],[2,0,1,1,1]);
test(43,[0,0,0,0,1],[1,0,0,0,0]);
test(70,[2,0,0,0,1],[2,0,0,0,1]);
test(92,[2,0,1,1,1],[1,0,1,1,2]);
test(106,[2,0,1,1,1],[2,0,0,1,1]);
test(182,[1,0,1,1,2],[1,0,0,1,0]);
test(326,[1,0,1,1,2],[1,0,0,1,0]);
test(866,[1,1,1,1,2],[1,1,1,1,2]);
test(1330,[2,1,2,2,3],[2,1,1,2,1]);

pair(D,a,b,t)={
  if (a^3+b^3!=D*t^3||t<=0||gcd(a,t)!=1||gcd(b,t)!=1,error("pair"));
};
pair(7,2,-1,1);
pair(20,19,1,7);
pair(34,631,-359,182);
pair(43,7,1,2);
pair(70,53,17,13);
pair(92,25903,-3547,5733);
pair(106,165889,-140131,25767);
pair(182,11,5,2);
pair(182,17,1,3);
pair(182,103,-101,7);
pair(866,13,-11,1);
pair(1330,11,-1,1);

P=[273,2457];
Q=[364,5824];
if (ellsub(ellinit([0,0,0,0,-432*182^2]),P,Q)!=[7644,668304],error("difference"));
print("Independent PARI rank calculation at 326: ",ellrank(ellinit([0,0,0,0,-432*326^2])));
quit
