\\ Flag one certifies the number field data unconditionally.
default(nbthreads,1);
default(parisizemax,300000000);
{
  for(i=1,3,
    a=[6,126,6][i]; b=[-1,593,2573][i];
    f=a*x^3+b*x^2-(3*a+b)*x+a;
    t=thueinit(f,1);
    sol=thue(t,1026);
    if(#sol,error([f,sol]));
    print([f,sol]);
  );
}
