\\ Quartic Thue classification and cube-content application.
default(nbthreads,1);
T=thueinit(x^4+2*x^3+2*x+1,1);
if(thue(T,1)!=[[-1,0],[0,-1],[0,1],[1,0]],error("Thue +1"));
if(thue(T,-1)!=[] || thue(T,3)!=[],error("Thue -1 or +3"));
if(thue(T,-3)!=[[-2,1],[-1,2],[1,-2],[2,-1]],error("Thue -3"));
K=bnfinit(x^3-4*1115,1);
if(K.cyc!=[3,3] || K.disc!= -134268300 || bnfcertify(K)!=1,error("class group / units"));
onM(m,a,b)=[12*m/(a+b),36*m*(a-b)/(a+b)];
fromM(m,P)=[(36*m+P[2])/(6*P[1]),(36*m-P[2])/(6*P[1])];
Q8=vecsort(fromM(7,ellmul(ellinit([0,-432*7^2]),onM(7,2,-1),8)));
if(Q8!=[-2452184545855,2596383146704]/733037580903,error("eighth pair"));
M=1115*91^3;
Q2=vecsort(fromM(M,ellmul(ellinit([0,-432*M^2]),onM(M,1001,-546),2)));
if(Q2!=[9889,14676]/17,error("scaled pair"));
print("All four certified Thue equations, the certified class group and both multiples verified.");quit
