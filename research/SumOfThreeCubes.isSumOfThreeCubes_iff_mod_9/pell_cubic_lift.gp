\\ Rank zero at 57 and an explicit two-cube source for 114.
{E=ellinit([0,0,0,0,-432*57^2]); R=ellrank(E); T=elltors(E);
if(R[2]!=0 || T[1]!=1,error("rank or torsion"));print([57,R,T]);
P=[313,5005]; F=ellinit([0,0,0,0,-432*114^2]);
if(!ellisoncurve(F,P) || ellrank(F)[2]!=1 || elltors(F)[1]!=1,error("114 Mordell group"));
s=12*114/P[1]; w=P[2]/(3*P[1]); x=(s+w)/2; y=(s-w)/2;
if(x^3+y^3!=114,error("cube sum"));print([114,x,y,114/s]);}
