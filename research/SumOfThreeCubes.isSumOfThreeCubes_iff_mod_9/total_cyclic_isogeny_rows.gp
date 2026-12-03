\\ Reproduce the finite X_0(15) and X_0(21) arithmetic in PARI/GP.
\\ The j-list is from Table 4 of Lozano-Robledo (2013).
js = [-25/2,-349938025/8,-121945/32,46969655/32768, \
      -189613868625/128,3375/2,-140625/8,-1159088625/2097152];
ts = [-2,-729/2,-32,-729/32,-1152,-18,-81/2,-81/128];
totals = [5,15,5,15,15,3,3,15];
levels = [5,3615,725,-15825,3447,-45,75,303];
{
for(i=1,#js,
  my(j=js[i], t=ts[i], polynomial=(x+3)^3*(x+27)-j*x);
  if(nfroots(,polynomial) != [t], error("rational parameter", i));
  my(residual=(polynomial/(x-t))*denominator(polynomial/(x-t)));
  if(!polisirreducible(Mod(1,7)*residual), error("cubic reduction", i));
  my(r=(t+3)/(t+27), factors=factor(denominator(r)));
  my(S=prod(k=1,matsize(factors)[1], factors[k,1]^ceil(factors[k,2]/3)), N=r*S^3);
  if(S!=totals[i] || N!=levels[i], error("normalization", i));
  for(k=1,i-1, if(ispower(N/levels[k],3), error("cube collision",[k,i])));
  print(if(i<=4,15,21),"  ",j,"  ",t,"  ",r,"  ",S,"  ",N);
);
}
