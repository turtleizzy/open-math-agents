\\ PARI/GP 2.15. The first experiment covers all rational pencil parameters.
check(flag,label) = if(!flag,error(label));
monic(u) = u/pollead(u);
t=-2/3;S=x+y;w=x-y;
L=1296*x+361*y+1225; M=-36*x^2+19*y^2+35; F=x^3+y^3+1;
Q=-(1+4*t^3)*S^2/4-3*w^2/4+3*t^2*S-3*t;
G=3*Q^2-3*z*M*Q+z^2*L*F;
co=vector(5,i,polcoef(G,i-1,x)); e=co[1];d=co[2];c=co[3];b=co[4];a=co[5];
invI=12*a*e-3*b*d+c^2; invJ=72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3;
disc=(4*invI^3-invJ^2)/27;
check(poldegree(disc,z)==12 && poldegree(disc,y)==12,"quartic discriminant bidegree");
check(poldisc(a)<0, "projection center outside every rational quartic");
\\ Principal subresultant of homogeneous partials. Terms of g have y-degree <= m.
psc(g,m,k)={my(du=deriv(g,y),dv=m*g-y*du,n=m-1-k,r=2*n);
  matdet(matrix(r,r,i,j,my(q=if(i<=n,du,dv),l=if(i<=n,i,i-n));if(j<l,0,polcoef(q,m-1+l-j,y))));}
interpolate(g,m,k,zdegree)={my(B=zdegree*2*(m-1-k),v=vector(B+1,i,psc(subst(g,z,i-1),m,k)),P=0,basis=1);
  for(i=0,B,P+=v[1]*basis;v=vector(#v-1,j,v[j+1]-v[j]);basis=basis*(z-i)/(i+1));
  check(subst(P,z,-1)==psc(subst(g,z,-1),m,k),"interpolation");
  P/content(P);}
p2=interpolate(disc,12,2,12);p1=interpolate(disc,12,1,12);
check([poldegree(p1),poldegree(p2)]==[231,210], "quartic subresultant degrees");
check(monic(gcd(p1,p2))==z^72*(z-3/17), "quartic common roots");
exc=subst(disc,z,3/17);
check(poldegree(exc,y)==10 && poldegree(gcd(exc,deriv(exc,y)))==0,"ten simple branch points");
print("Verified every nonzero rational pencil parameter for V=(-36,19,35)/3, t=-2/3.");

\\ Octavic for a cone at the integer projective numerator V. The auxiliary
\\ parameter z=h satisfies t=-h^2 in the algebraic closure.
octavic(V)={my(j=z^6-1,dir=[3*z*y^2+6*z*y+z*j,-3*z*y^2+6*z*y-z*j,3*y^2-6*z^3*y-j],u=3*y^2+6*z^3*y-j);
  9*sum(i=1,3,V[i]*dir[i]^2)^2 - 12*sum(i=1,3,V[i]^2*dir[i])*u^3;}
g23=Mod(1,23)*subst(octavic([-36,19,35]),z,4);
check(Mod(3*4^2-2,23)==0 && poldegree(g23,y)==8 && poldegree(gcd(g23,deriv(g23,y)))==0,"smooth fixed cone");
print("Verified the remaining cone has genus three.");

vertices = [[-36,19,35,3], [-1010,-583,1071,6], [-317,245,258,6], [-42,31,41,6], [13,14,27,6], [-321,-61,322,9], [-1463,-1170,1679,12], [-357,11,358,15], [-293,168,275,15], [-1652,-1021,1773,18], [-1161,-455,1184,18], [-152,15,161,18], [-139,56,155,22], [-692,-287,709,23], [-77,-17,148,29], [-83,-42,155,30], [-1376,-1351,1719,42], [-779,291,770,42], [-1213,-1089,1456,45], [-484,223,483,45], [-710,429,665,51], [-1787,203,1788,54], [-1449,-239,1454,54], [-627,-112,643,54], [4,49,271,56], [-833,-258,851,57], [-245,200,303,57], [-1337,-726,1409,60], [-535,63,562,60], [-301,-6,373,60]];
{for(i=1,#vertices,my(V=vertices[i],g=octavic(V));
  check(sum(j=1,3,V[j]^3)==114*V[4]^3,"center on cubic");
  check(poldegree(g,z)<=28 && poldegree(g,y)==8,"octavic bidegree");
  p2=interpolate(g,8,2,28);p1=interpolate(g,8,1,28);
  check(monic(gcd(p1,p2))==z^12*(z^6-1)^2,"cone subresultants"));}
print("Verified all eligible slopes for 30 cone vertices.");
quit
