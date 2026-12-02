\\ Run with PARI/GP 2.15.4 using gp -fq fields.gp.
default(parisizemax,500000000);
bad=[2,3,17,19,199,307,2341];
K=bnfinit(x^3-114,1);
if(!bnfcertify(K)||K.cyc!=[3]||K.tu[1]!=2,error("cubic field certification"));
cubic(q)=vector(3,i,polcoef(lift(q),i-1));
C=List([cubic(-1),cubic(K.fu[1]*norm(K.fu[1]))]);
for(i=1,#bad,v=idealprimedec(K,bad[i]);for(j=1,#v,pr=v[j];b=bnfisprincipal(K,idealpow(K,pr,3));if(b[1]!=[0]~,error("cubic ideal"));a=nfbasistoalg(K,b[2]);if(norm(a)<0,a=-a);if(idealhnf(K,a)!=idealpow(K,pr,3),error("cubic generator"));listput(C,cubic(a))));
v=polcompositum(x^3-114,x^2+x+1,1)[1];g=v[1];A=v[2];Z=v[3];
K=bnfinit(g,1);if(!bnfcertify(K)||K.cyc!=[3,3]||K.tu[1]!=6,error("sextic field certification"));
if(A^3!=114||Z^2+Z+1!=0,error("field embeddings"));
M=matrix(6,6,i,j,polcoef(lift(A^((j-1)%3)*Z^((j-1)\3)),i-1));h=M^-1;
sextic(q)=my(w=h*vector(6,i,polcoef(lift(q),i-1))~,den=denominator(w));concat([den],Vec(den*w));
S=List([sextic(-1),sextic(K.fu[1]),sextic(K.fu[2])]);
for(i=1,#bad,v=idealprimedec(K,bad[i]);for(j=1,#v,pr=v[j];b=bnfisprincipal(K,idealpow(K,pr,3));if(b[1]!=[0,0]~,error("sextic ideal"));a=nfbasistoalg(K,b[2]);if(idealhnf(K,a)!=idealpow(K,pr,3),error("sextic generator"));listput(S,sextic(a))));
print(Vec(C));print(Vec(S));
