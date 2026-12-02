default(parisizemax,500000000);default(nbthreads,1);
{
 n=114;t=32070411/9;delta=-3*t^2;B=delta*n^2/4;E=ellinit([0,0,0,0,B]);
 print(["k",factor(n*t/24),B]);m=ellminimalmodel(E,&tr);print([m[1..5],tr]);print(elltors(E));
 R=ellrankinit(E);print([apply(b->b.disc,R[3]),ellrank(R,1)]);print("cert=",apply(b->bnfcertify(b),R[3]));
}
