{
my(p=5, rows=[[2,0],[2,3],[4,4]]);
forstep(d=2,6,2,
 my(g=ffgen(ffinit(p,d)), u=ffprimroot(g), x=1+0*g, q=p^d, ct=vector(3,j,3),f);
 for(t=1,q,
   if(t==q,x=0*g);
   for(j=1,3,
     f=114-(rows[j][1]*x^3+x+rows[j][2])^3;
     ct[j]+=if(f==0,1,if(f^((q-1)/3)==1,3,0))
   );
   x*=u
 );
 print("degree ",d,": ",ct)
)
}
