\\ Run with gp -fq Dec29AGIQuadraticTotal.gp. Tested with PARI/GP 2.15.
\\ In the notation of the note x=p, y=w, z=L.
default(parisizemax,1000000000);
cert(ok,msg="failed check")=if(!ok,error(msg))
mul(a,b)=[a[1]*b[1]+2*a[2]*b[3]+2*a[3]*b[2],a[1]*b[2]+a[2]*b[1]+2*a[3]*b[3],a[1]*b[3]+a[2]*b[2]+a[3]*b[1]];
adj(a)=[a[1]^2-2*a[2]*a[3],2*a[3]^2-a[1]*a[2],a[2]^2-a[1]*a[3]];
nm(a)=mul(a,adj(a))[1];
tr(a)=3*a[1];
ff(r)=1-6*r*(1-r)^2;
c=x^3*y^7 + 4*x^3*y^6 - 45*x^3*y^5 + 104*x^3*y^4 - 97*x^3*y^3 + 36*x^3*y^2 - 23*x^3*y + 16*x^3 - 3*x^2*y^7 + 21*x^2*y^6 - 54*x^2*y^5 + 75*x^2*y^4 - 75*x^2*y^3 + 27*x^2*y^2 + 24*x^2*y - 15*x^2 + 6*x*y^6 - 18*x*y^5 + 75*x*y^3 - 126*x*y^2 + 81*x*y - 12*x - y^7 + 2*y^6 + 9*y^5 - 32*y^4 + 46*y^3 - 45*y^2 + 41*y - 19;
cert(polisirreducible(subst(c,y,0)));
cert(poldegree(content(c))<1);
cert(subst(c,y,2)==-27*(x-1)*(x+1)*(2*x+1));
hh=(y-1)^6+10*(y-1)^3-2;
rr=poldisc(c,x)/(-27*hh^3);
cert(type(rr)=="t_POL" && poldegree(rr)==10);
cert(poldegree(gcd(hh*rr,deriv(hh*rr,y)))<1);
u=[0,1,x];
vv=[y^2-1,y*(y-2),y-2];
v=adj(vv)*(1+2*x^3)/(3*(adj(vv)[3]+x*adj(vv)[2]));
v2=mul(v,v);
h=mul(u,u)-2*v;
cert(tr(u)==0 && tr(mul(u,v))==nm(u));
zz=x*(y^3-3*y+4)-(y^3-3*y^2+1);
cert(h[2]*v2[3]-h[3]*v2[2]==2*(2*x^3+1)^2*(y^3-2)*c/(9*(y-2)*zz^3));
iv2=mul(vv,vv)/mul(v,vv)[1]^2;
aa=iv2[1]-4*iv2[3]; ab=6*iv2[3];
cert(iv2[2]==2*iv2[3]);
a=-aa/ab;
k=-h[3]/v2[3]; j0=-h[1]-k*v2[1];
d=1/j0;
b0=tr(mul(u,adj(v)));
lam=-ff(a)*d^5*b0^2;
cert(a==(y-1)*((y-1)^3-4)/(2*(y-2)*(y^3-2)));
cert(ff(a)==hh^2/(4*(y-2)^3*(y^3-2)^3));
cert(b0==2*(2*x^3+1)^2*(x*y+1)*hh/((y-2)*zz^2));
cert(vector(3,i,subst(subst(lam,y,2),x,[1,-1,-1/2][i]))==[108/3125,12/3125,0]);
cert(vector(3,i,subst(subst(denominator(lam),y,2),x,[1,-1,-1/2][i])!=0)==[1,1,1]);
print("Trigonal parametrization and collision checks passed.");
\\ Primitive resultant as a polynomial in z=L.
aN=numerator(lam); aD=denominator(lam);
cert(gcd(aN,aD)==1);
cert(poldegree(gcd(aD,c))==0);
cert(poldegree(gcd(aN,c))==0);
cert(poldegree(gcd(numerator(v2[3]),c))==0);
res=polresultant(c,aN-z*aD,x);
cert(poldegree(res,z)==3);
cols=vector(4,i,polcoef(res,i-1,z));
basefac=gcd(cols);
cols=vector(4,i,cols[i]/basefac);
fac=gcd(vector(4,i,content(cols[i])));
cols=vector(4,i,cols[i]/fac);
if(polcoef(cols[1],120,y)<0,cols=-cols);
cert(vector(4,i,poldegree(cols[i]))==[120,120,120,120]);
cert(poldegree(gcd(cols))<=0);
cert(gcd(vector(4,i,content(cols[i])))==1);
cert(vector(4,i,denominator(cols[i]))==[1,1,1,1]);
J=sum(i=0,3,z^i*cols[i+1]);
print("Resultant bidegree ",[poldegree(J,y),poldegree(J,z)]);
\\ Newton polygon at three. The columns are numbered from one.
vp(x0,ll)=if(x0==0,1000,valuation(x0,ll))
at2=vector(4,j,subst(cols[j],y,2+y));
cert(vector(4,j,vecmin(vector(121,i,3*(j-1)+3*vp(polcoef(at2[j],i-1,y),3)+i-1)))==[126,128,129,129]);
cert(vector(3,j,polcoef(at2[1],j-1,y))==[0,0,0]);
cert(vp(polcoef(at2[1],3,y),3)==41 && vp(polcoef(at2[1],120,y),3)==2);
cert(vector(4,j,vp(polcoef(at2[j],0,y),3))==[1000,44,41,40]);
cert(vecmin(vector(120,i,2*i+vp(polcoef(at2[2],i,y),3)))>44);
cert(vecmin(vector(120,i,2*i+vp(polcoef(at2[3],i,y),3)))>41);
cert(vecmin(vector(120,i,2*i+vp(polcoef(at2[4],i,y),3)))>40);
cert(vecmin(vector(117,i,2*i+vp(polcoef(at2[1],i+3,y),3)))>41);
cert(vecmin(vector(117,i,3*i+vp(polcoef(at2[1],i+3,y),3)))>=43);
cert(vecmin(vector(120,i,3*i+vp(polcoef(at2[2],i,y),3)))>=46);
cert((polcoef(at2[1],3,y)/3^41-polcoef(at2[2],0,y)/3^44)%9==0);
\\ For h=1 and h=3 enumerate the two coefficients modulo 9 and 27.
disc3(powL,powW,normp,md) = {
  my(rows=vector(4,j,subst(at2[j],y,3^powW*y)*3^((j-1)*powL-normp)));
  cert(vector(4,j,denominator(rows[j]))==[1,1,1,1]);
  select(a->a%3 && vecmax(vector(md,k,vp(sum(j=1,4,a^(j-1)*subst(rows[j],y,k)),3)))>=vp(md,3),[0..md-1]);
};
cert(disc3(1,1,43,9)==[2,8]);
cert(disc3(3,2,47,27)==[4,11,13,22]);
cert(vecmin(vector(121,i,i-1+vp(polcoef(at2[1],i-1,y),3)))==44);
cert(vecmin(vector(117,i,i+3+vp(polcoef(at2[1],i+3,y),3)))>44);
cert(vecmin(vector(3,j,vecmin(vector(121,i,i-1+vp(polcoef(at2[j+1],i-1,y),3)+2*j))))>44);
print("Three-adic tests passed.");
\\ Newton tests at two.
cert(vector(4,j,polcoef(cols[j],120,y)%2)==[1,1,0,1]);
oddcols=vector(4,j,subst(cols[j],y,1+2*y));
cert(vector(4,j,vp(polcoef(oddcols[j],0,y),2))==[16,21,28,30]);
cert(vecmin(vector(120,i,vp(polcoef(oddcols[1],i,y),2)))>16);
cert(vecmin(vector(120,i,vp(polcoef(oddcols[2],i,y),2)))>=21);
cert(vecmin(vector(120,i,vp(polcoef(oddcols[3],i,y),2)))>=28);
cert(vecmin(vector(120,i,vp(polcoef(oddcols[4],i,y),2)))>30);
evencols=vector(4,j,subst(at2[j],y,2*y));
cert(vp(polcoef(evencols[1],3,y),2)==10);
cert(vecmin(vector(117,i,vp(polcoef(evencols[1],i+3,y),2)))>10);
cert(vector(3,j,vp(polcoef(evencols[j+1],0,y),2))==[4,3,0]);
cert(vecmin(vector(120,i,vp(polcoef(evencols[2],i,y),2)))>4);
cert(vecmin(vector(120,i,vp(polcoef(evencols[3],i,y),2)))>=3);
cert(vecmin(vector(120,i,vp(polcoef(evencols[4],i,y),2)))>0);
\\ L=4*u. For u=u0+8*x and w=w0+a*y the specified power
\\ of two is removed and the residual polynomial checked modulo two.
disc2(u0,w0,a0,h0,reduction) = {
  my(tst=subst(subst(J,y,w0+a0*y),z,4*(u0+8*x))/2^h0);
  cert(denominator(tst)==1);
  cert((tst-reduction)*Mod(1,2)==0);
};
disc2(1,0,2,8,1);
disc2(5,0,2,8,1);
disc2(3,0,4,11,1);
disc2(3,2,4,10,1);
disc2(7,0,4,10,1);
disc2(7,2,4,12,y+x+x^2);
print("Two-adic tests passed.");
\\ Collision factor tests.
for(i=0,1,cert(polisirreducible(3125*x^2*(x+1)^3-(12+960*i))));
cert(3125*x^2*(x+1)^3-108==(5*x+2)^2*(125*x^3+275*x^2+135*x-27));
cert(polisirreducible(125*x^3+275*x^2+135*x-27));
print("All checks passed.");
