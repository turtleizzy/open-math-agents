\\ On this fixed fiber check the rank bound, its descent field, and the
\\ reduction that certifies primitivity at both 2 and 3 of the index of P.
default(nbthreads,1);
E=ellinit([0,0,457,0,0]); B=ellrankinit(E);
if(#B[3]!=1 || B[3][1].disc!=-2506188 || bnfcertify(B[3][1])!=1,error("descent field"));
r=ellrank(B); if(r[1]!=1 || r[2]!=1,error("rank bounds"));
P=[-1271/36,-29791/216];
if(!ellisoncurve(E,P),error("rational image"));
E23=ellinit([0,0,457,0,0],23);
if(ellcard(E23)!=24 || ellorder(E23,P)!=24,error("order at 23"));
if(elllocalred(E,2)[4]!=1 || elllocalred(E,3)[4]!=2,error("component groups"));
print([r[1],r[2],ellcard(E23),ellorder(E23,P)]);
quit
