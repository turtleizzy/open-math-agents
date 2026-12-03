E=ellinit([30,0,986,0,0]); P=[-102,1156];
r=ellrank(E); tor=elltors(E);
if (r[1]!=1 || r[2]!=1 || r[3]!=0 || tor[1]!=3, error("rank or torsion"));
F=ellinit(E,47);
if (ellcard(F)!=36 || ellmul(F,P,12)!=[Mod(0,47),Mod(0,47)], error("reduction"));
print("417: ",r,", torsion ",tor,", #E(F47)=",ellcard(F),", [12]P=",ellmul(F,P,12));
A=ellinit([6,0,-10,0,0]); Q=[-10,20];
if (ellmul(A,Q,2)!=[20,50] || ellmul(A,Q,3)!=[-3,1],error("57: tripling"));
print("57: [2]Q=",ellmul(A,Q,2),", [3]Q=",ellmul(A,Q,3));
