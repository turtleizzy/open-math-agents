\\ Frobenius and Mordell-Weil sieve for the two Picard quotient curves.
default(nbthreads, 1);
default(parisizemax, 300000000);

tracepower(p, d, f) = {
  my(alpha = ffgen(ffinit(p, d), 'alpha), q = p^d);
  my(g = ffprimroot(alpha), u = 0*alpha, count = 0);
  for(j = 0, q-1,
    my(value = subst(f, 'x, u));
    if(value == 0, count++, if(value^((q-1)/3) == 1, count += 3));
    u = if(j == 0, alpha^0, u*g)
  );
  \\ There is one further point above infinity.
  q - count
};

picardpoly(p, f) = {
  my(s = vector(3, d, tracepower(p, d, f)), a = s[1]);
  my(b = (a^2-s[2])/2, c = (a^3-3*a*s[2]+2*s[3])/6);
  x^6 - a*x^5 + b*x^4 - c*x^3 + p*b*x^2 - p^2*a*x + p^3
};

admissible(p, n, R, W) = {
  \\ All three degenerating residue discs are ruled out by their distinct
  \\ elliptic traces, verified in sieve().
  if(#R == 1 || R[1] == 0, return([0,0]));
  my(r = (1-R[2]/(4*n))/2, v = -R[1]/(4*n));
  if(r*(1-r) != n*v^3 || r^2-r+1 == 0, error("parameter reduction"));
  my(M = -(r^3+3*r^2-6*r+1)/(27*(r-1)));
  my(K = 9*(r-1)/(v*(r^2-r+1)), c = K*M);
  if(n-c^3 == 0, error("singular good-branch model"));
  my(f = (x-c)*(n-x^3)/K);
  \\ Use the simple-ramification quartic reciprocal model of D2.
  my(g = x*(n*x^3-(1+c*x)^3)/K^2);
  [picardpoly(p,f)%W == 0, picardpoly(p,g)%W == 0]
};

sieve(p, n, size, orderP, traces) = {
  my(E = ellinit([0,0,0,0,16*n^2], p));
  my(P = [Mod(-48,p), Mod(312,p)], T = [Mod(0,p), Mod(456,p)]);
  if([ellcard(E), ellorder(E,P), ellorder(E,T)] != [size, orderP, 3],
     error("reduced group orders"));
  my(e = ellap(ellinit([0,0,0,0,-432],p)));
  my(en = ellap(ellinit([0,0,0,0,-432*n^2],p)));
  if([e,en] != traces || e == en || Mod(n,p)^((p-1)/3) == 1,
     error("degeneration check"));
  my(W = x^2 - e*x + p, cache = Map(), A = matrix(2,3,i,j,List()));
  for(j = 0, 2, for(k = 0, orderP-1,
    my(R = elladd(E,ellmul(E,P,k),ellmul(E,T,j)), key = lift(R), pass);
    if(!mapisdefined(cache,key,&pass),
       pass = admissible(p,n,R,W); mapput(cache,key,pass));
    for(i = 1, 2, if(pass[i], listput(A[i,j+1], k)))
  ));
  matrix(2,3,i,j,Vec(A[i,j]))
};

{
  my(E3 = ellinit([0,0,0,0,16*3^2]), B3 = ellrankinit(E3));
  if(#B3[3] != 1 || B3[3][1].disc != -972 || bnfcertify(B3[3][1]) != 1 ||
     ellrank(B3) != [0,0,0,[]] || elltors(E3) != [3,[3],[[0,12]]],
     error("rank-zero comparison at n=3"));
  my(n = 114, E = ellinit([0,0,0,0,16*n^2]), B = ellrankinit(E));
  my(P = [-48,312], T = [0,456]);
  if(#B[3] != 1 || B[3][1].disc != -87723 || bnfcertify(B[3][1]) != 1,
     error("uncertified descent field"));
  if(ellrank(B) != [1,1,0,[P]] || elltors(E) != [3,[3],[T]],
     error("Mordell-Weil rank or torsion"));
  if(ellsaturation(E,[P],14) != [P], error("index not locally saturated"));
  my(S = sieve(13,n,12,2,[5,2]));
  my(U = sieve(31,n,21,21,[-4,11]), V = sieve(37,n,39,39,[11,-1]));
  if(S[1,] != [[],[],[]], error("D1 residue classes"));
  if(U[2,] != [[9,15,18],[1,4,16],[2,8,11]], error("D2 modulo 31"));
  if(V[2,] != [[2,5,32],[6,15,18],[19,28,31]], error("D2 modulo 37"));
  for(j = 1, 3,
    foreach(U[2,j], k, if((k-j+1)%3, error("first congruence")));
    foreach(V[2,j], k, if((k-j+2)%3, error("second congruence")))
  );
  print("Passed field certification, rank, torsion, saturation, and local sieve.");
}
