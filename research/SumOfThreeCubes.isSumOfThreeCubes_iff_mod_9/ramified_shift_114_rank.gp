\\ PARI 2.15.4. Use the exact bnf objects passed to the two-descent.
\\ Run gp -q ramified_shift_114_rank.gp from this directory.
default(nbthreads, 1);
{
  my(coefficients=[-1616061335672254464,-7728,196560]);
  my(discriminants=[-10959535638723,-25195212,-2484300]);
  for(i = 1, #coefficients,
    my(B=coefficients[i], E=ellinit([0,B]));
    my(K = ellrankinit(E));
    if(#K[3]!=1, error("unexpected number of cubic fields"));
    my(bnf = K[3][1]);
    if(bnf.disc!=discriminants[i], error("unexpected cubic field"));
    if(bnfcertify(bnf)!=1, error("uncertified cubic field"));
    my(rank = ellrank(K), torsion = elltors(E));
    if(rank != [0,0,0,[]] || torsion[1]!=1, error("unexpected Mordell-Weil group"));
    print([B,bnf.disc,rank,torsion]);
  );
}
