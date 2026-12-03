\\ Run with PARI/GP >= 2.15: gp -fq radial_integral_triple_exclusion.gp
{ verify() =
  th = thueinit(x^3 - 3*x - 1, 1);
  slopes = List();
  for(i=1,4, sol=thue(th,[1,-1,3,-3][i]); for(j=1,#sol, if(sol[j][2]>0, listput(slopes,sol[j][1]/sol[j][2]))));
  if (Set(Vec(slopes)) != Set([-2,-3/2,-1,-1/2,-1/3,0,1,2]), error("Thue slopes"));
  xx=27189/2; yy=-23661/2; zz=-7371; nn=xx^3+yy^3+zz^3; gg=gcd(2*(xx+yy),2*zz); jj=2*(xx+yy)/gg; ii=2*zz/gg;
  ee=ellinit([0,0,0,0,-432*jj^3*nn^2*(jj^3+4*ii^3)]); old=[12*jj^2*nn/(xx+yy),36*jj^3*nn*(xx-yy)/(xx+yy)]; new=ellmul(ee,old,3);
  hh=12*jj*nn/new[1]; ww=hh*new[2]/(36*jj^2*nn); result=[(jj*hh+ww)/2,(jj*hh-ww)/2,ii*hh];
  if (ellorder(ee,old)!=0 || nn!=456121449000 || result!=[421322,-516578,398034],error("example"));
  xx=41/3; yy=40/3; zz=-17; nn=10; jj=27; ii=-17;
  ee=ellinit([0,0,0,0,-432*jj^3*nn^2*(jj^3+4*ii^3)]);
  old=[12*jj^2*nn/(xx+yy),36*jj^3*nn*(xx-yy)/(xx+yy)]; new=ellmul(ee,old,3);
  hh=12*jj*nn/new[1]; ww=hh*new[2]/(36*jj^2*nn); result=6433*[(jj*hh+ww)/2,(jj*hh-ww)/2,ii*hh];
  if (ellorder(ee,old)!=0 || (result!=[49213,43397,-58310] && result!=[43397,49213,-58310]),error("denominator-three example"));
  print("Verified the cubefree tripling exclusions and both noncubefree examples.");
}
iferr(verify(),err,print(err); quit(1));
quit(0);
