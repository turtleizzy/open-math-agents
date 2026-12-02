default(nbthreads,1);
{
for(i=1,2,
 my(b=[196560,-57375][i],e=ellinit([0,b]),k=ellrankinit(e));
 if(#k[3]!=1,error("additional number field"));
 if(bnfcertify(k[3][1])!=1,error("field failed certification"));
 my(v=ellrank(k),tor=elltors(e));
 if(v!=[0,0,0,[]]||tor[1]!=1,error("unexpected group"));
 print([b,k[3][1].disc,v,tor])
)
}
quit
