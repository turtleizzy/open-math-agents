from itertools import product,combinations
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
# Fermat variables X,Y,Z,U with x³+y³+z³+U³=0, U=−∛n W
pairs=(((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))
lines=list(product(range(3),range(3),range(3)))
def eqs(line):
 t,i,j=line
 return [(*pairs[t][0],i),(*pairs[t][1],j)]
def row(x,y,k):
 return [1 if h==x else (pow(2,k,7) if h==y else 0) for h in range(4)]
def meets(A,B):
 # roots 2,4 of unity mod7; reduction smooth and incident graph preserved.
 mat=Matrix([row(*r) for r in eqs(A)+eqs(B)])
 return int(mat.det())%7==0
active=set(lines); basis=[]
while active:
 l=min(active); basis.append(l)
 active={u for u in active if not meets(l,u)}
if len(basis)!=6:
 def search(can,chosen):
  if len(chosen)==6:return chosen
  while can:
   l=can[0];can=can[1:]
   r=search([u for u in can if not meets(l,u)],chosen+[l])
   if r:return r
 basis=search(lines,[])
def vec(line):
 if line in basis: return Matrix([0]+[int(x==line) for x in basis])
 E=[int(meets(x,line)) for x in basis]
 assert sum(E) in (2,5)
 return Matrix([1 if sum(E)==2 else 2]+[-x for x in E])
def encode(eqq):
 out={}
 for a,b,k in eqq:
  if a>b:a,b,k=b,a,-k
  out[a,b]=k%3
 t=next(t for t in range(3) if set(pairs[t])==set(out))
 return (t,*[out[pr] for pr in pairs[t]])
def action(line,g):
 pp=([1,2,0,3] if g=='rotation' else range(4))
 return encode([(pp[a],pp[b],(-k if g=='conj' else k)+((b==3)-(a==3) if g=='cube' else 0)) for a,b,k in eqs(line)])
def matrix(g):
 ls=[vec(action(x,g)) for x in basis]
 H=(Matrix([3]+[-1]*6)+sum(ls, Matrix.zeros(7,1)))/3
 return Matrix.hstack(H,*ls)
G={g:matrix(g) for g in ('rotation','cube','conj')}
assert basis==[(0,0,0),(0,1,1),(0,2,2),(1,0,1),(1,1,2),(1,2,0)]
print('six skew lines:',basis)
for gs in [('cube','conj'),('rotation','conj'),('rotation','cube'),tuple(G)]:
 M=Matrix.vstack(*[G[x]-Matrix.eye(7) for x in gs])
 print(gs, list(smith_normal_form(M,domain=ZZ).diagonal()))
for x in G:print(x,G[x].tolist())
D=Matrix.hstack(Matrix.eye(6),Matrix([3]+[-1]*5))
for gs in [('cube','conj'),('rotation','conj'),('rotation','cube'),tuple(G)]:
 M=Matrix.vstack(*[D*G[x][:,:6]-Matrix.eye(6) for x in gs])
 print('affine',gs,list(smith_normal_form(M,domain=ZZ).diagonal()))

M=Matrix.vstack(*[G[x]-Matrix.eye(7) for x in G])
minor=M[[0,1,2,3,9,14],:6]
assert minor.det()==1
print('projective minor:',minor.tolist())
assert G['rotation']**3==G['cube']**3==G['conj']**2==Matrix.eye(7)
assert G['rotation']*G['cube']==G['cube']*G['rotation']
assert G['rotation']*G['conj']==G['conj']*G['rotation']
assert G['conj']*G['cube']*G['conj']==G['cube']**2
