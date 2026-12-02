\\ Both sides have degree at most 60 separately in p and q.
{
  for (p=0, 60, for (q=0, 60,
    a=x; b=1; c=-p*x-q;
    f=3*(4*a^3*b^3-(c^3-a^3-b^3)^2);
    t=p^3+q^3+1;
    expected=-2^12*3^16*t*((t-p^3)*(t-q^3)*(t-1))^3;
    if (poldegree(f)!=6 || poldisc(f)!=expected, error([p,q]));
  ));
  print("3721 exact discriminants agree");
}
