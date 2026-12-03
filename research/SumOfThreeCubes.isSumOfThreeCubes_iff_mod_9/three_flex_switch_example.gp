\\ Replay the local computation at 11 using 200 digits of input precision.
radial_multiple(P, k, n) = {
  my(s=P[1]+P[2], lambda=P[3]/s);
  my(E=ellinit([0,0,0,0,-432*n^2*(1+4*lambda^3)]));
  my(Q=ellmul(E,[12*n/s,36*n*(P[1]-P[2])/s],k));
  my(sum_out=12*n/Q[1], diff_out=Q[2]/(3*Q[1]));
  [(sum_out+diff_out)/2,(sum_out-diff_out)/2,lambda*sum_out];
};
vals11(P) = vector(3,i,valuation(P[i],11));
check_example() = {
  my(P=vector(3,i,[-2,4,21][i]/11+O(11^200)));
  my(Q=radial_multiple(P,3,7));
  my(S=radial_multiple([Q[2],Q[3],Q[1]],847,7),R=[S[3],S[1],S[2]]);
  my(T=radial_multiple(R,1331,7));
  if(vals11(P)!=[-1,-1,-1] || vals11(Q)!=[-1,-1,2] ||
     vals11(R)!=[-3,-3,0] || vals11(T)!=[0,0,0],error("coordinate valuations"));
  if(valuation(7-R[3]^3,11)!=1,error("cube residue depth"));
  if(vector(3,i,lift(Mod(lift(T[i]),11)))!=[5,6,6],error("final residues"));
  print("Denominator valuations at 11: 1, 1, 3, 0. Final residues: (5, 6, 6).");
};
check_example()
