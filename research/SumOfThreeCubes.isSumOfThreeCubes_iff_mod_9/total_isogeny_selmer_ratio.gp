\\ Verify the tame ratio on two locally soluble sum planes of level 42.
{
  for(i=1,2,
    my(s=if(i==1,116670,65640),n=42,u=2*s,k=(s^3-n)/3,l=u^3-27*k);
    my(e=ellinit([u,0,k,0,0]),f=ellinit([u,0,k,-5*u*k,-k*(u^3+7*k)]));
    if(e.disc!=k^3*l || f.disc!=k*l^3,error("discriminants"));
    my(ps=factor(abs(k*l))[,1],ratio=1);
    for(j=1,#ps,
      my(p=ps[j]);
      if((6*n)%p,
        my(cp=elllocalred(f,p)[4]/elllocalred(e,p)[4]);
        my(pred=if(k%p==0,1/3,if(p%3==1,3,1)));
        if(cp!=pred,error("incorrect local ratio"));
        ratio*=cp
      )
    );
    if(ratio!=if(i==1,1/81,27),error("tame product"));
    print([s,k,l,ratio])
  )
}
