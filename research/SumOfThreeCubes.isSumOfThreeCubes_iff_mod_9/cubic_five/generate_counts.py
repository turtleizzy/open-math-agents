"""Regenerate the four finite-field enumeration modules from the sparse field relations."""
from pathlib import Path
root=Path(__file__).resolve().parent.parent
def step(d,t):
 top,r=divmod(t,5**(d-1))
 if d!=4:
  return 2*top%5+5*(r%5**(d-2))+5**(d-1)*((r//5**(d-2)+2*top)%5)
 return 2*top%5+5*((r%5+top)%5)+25*(r//5%5)+125*((r//25+top)%5)
def linear(d,a,x,y):
 return sum(((x//5**i+a*(y//5**i))%5)*5**i for i in range(d))
def const(x,c):
 return x-x%5+(x+c)%5
spec=[]
for d in (2,4,6):
 q=5**d;x=1;lg={}
 for i in range(q-1):
  assert x not in lg;lg[x]=i;x=step(d,x)
 assert x==1
 ex={e:x for x,e in lg.items()}
 cube=lambda x:ex[3*lg[x]%(q-1)] if x else 0
 bits=sum(1<<x for x,i in lg.items() if i%3==0)
 def weight(x):
  f=const(linear(d,4,0,cube(x)),4)
  return 1 if f==0 else 3*((bits>>f)&1)
 watts=sum(weight(t)<<(2*t) for t in range(q))
 tots=tuple(3+sum(weight(const(linear(d,a,t,cube(t)),c)) for t in range(q)) for a,c in [(2,0),(2,3),(4,4)])
 spec.append((d,bits,watts,tots))
 print(d,tots)
pre='''module

/-! Finite-field point counts for the three surviving mixed cubic reductions at 5.
A field element is encoded by its base-five coefficients. Every multiplicative
orbit is traversed using the primitive variable in the polynomials
X² = 2+2X, X⁴ = 2+X+X³, and X⁶ = 2+2X⁵ respectively. -/

namespace ThreeCubesResearch.CubicFiveCounts

@[expose] public def step (d t : Nat) : Nat :=
  let top := t / 5^(d-1)
  let r := t % 5^(d-1)
  if d=4 then
    2*top%5+5*((r%5+top)%5)+25*(r/5%5)+125*((r/25+top)%5)
  else
    2*top%5+5*(r%5^(d-2))+5^(d-1)*((r/5^(d-2)+2*top)%5)

@[expose] public def linear : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | d+1, a, x, y => (x+a*y)%5 + 5*linear d a (x/5) (y/5)

@[expose] public def const (x c : Nat) := x-x%5+(x+c)%5
@[expose] public def weight (table t : Nat) := (table >>> (2*t)) &&& 3

/-- Check the residue tables at every nonzero field element and count the three
affine curves. Count the input t=0 separately and add the infinity points. -/
@[expose] public def walk (d bits table : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | 0, x, y, i, j, k => (x,y,i,j,k)
  | m+1, x, y, i, j, k =>
    let f := const (linear d 4 0 y) 4
    let expect := if f=0 then 1 else if bits.testBit f then 3 else 0
    if bits.testBit x != decide (m%3=2) || weight table x != expect then
      (0,0,0,0,0)
    else
      let h := linear d 2 x y
      let z := linear d 4 x y
      walk d bits table m (step d x) (step d (step d (step d y)))
        (i+weight table h) (j+weight table (const h 3))
        (k+weight table (const z 4))

'''
# At base iteration m=q-2 and q=1 mod 3 -> m=2 mod3 exactly for x cube.
for d,b,w,ct in spec:
 pre+=f'@[expose] public def cubes{d} : Nat := 0x{b:x}\n\n'
 pre+=f'@[expose] public def weights{d} : Nat := 0x{w:x}\n\n'
 if d<6:
  pre+=f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
public theorem count{d} :
    walk {d} cubes{d} weights{d} (5^{d}-1) 1 1
      (3+weight weights{d} 0) (3+weight weights{d} 3) (3+weight weights{d} 4) =
    (1,1,{ct[0]},{ct[1]},{ct[2]}) := by decide +kernel

#print axioms count{d}

'''
 else:
  chunk=126;q=5**d
  nblocks=(q-2)//chunk+1
  pre+=f'''@[expose] public def group6 : Nat → Nat × Nat × Nat × Nat × Nat
  | 0 => (1,1,3+weight weights6 0,3+weight weights6 3,3+weight weights6 4)
  | k+1 =>
    let (x,y,i,j,l) := group6 k
    walk 6 cubes6 weights6 (min {chunk} (15624-{chunk}*k)) x y i j l

'''
  wt=lambda v:(w>>(2*v))&3
  x=y=1
  i,j,l=[3+wt(v) for v in (0,3,4)]
  old='group6 0'
  for k in range(nblocks):
   start=(x,y,i,j,l);end=min(chunk,q-1-chunk*k)
   assert end%3==0
   for idx in range(end):
    h=linear(d,2,x,y);z=linear(d,4,x,y)
    i+=wt(h);j+=wt(const(h,3));l+=wt(const(z,4))
    x=step(d,x);y=step(d,step(d,step(d,y)))
   label='count6' if k+1==nblocks else 'group6_'+str(k+1)
   visibility='public' if k+1==nblocks else 'private'
   prev= 'rfl' if k==0 else f'group6_{k}'
   pre+=f'''set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
{visibility} theorem {label} : group6 {k+1} = ({x},{y},{i},{j},{l}) := by
  rw [group6]
'''
   if k:pre+=f'  rw [group6_{k}]\n'
   pre+='  decide +kernel\n\n'
  assert (i,j,l)==ct and x==1 and y==1
  pre+='#print axioms count6\n\n'

pre+='end ThreeCubesResearch.CubicFiveCounts\n'
(root/'CubicFiveCounts.lean').write_text(pre)

d=root
p=d/'CubicFiveCounts.lean'
s=p.read_text()
parts=[]
for k in [1,42,83]:
 i=s.index(f'private theorem group6_{k}');parts.append(s.rindex('set_option maxRecDepth',0,i))
n='ThreeCubesResearch.CubicFiveCounts'
(d/'CubicFiveCountsCore.lean').write_text(s[:parts[0]]+'end '+n+'\n')
for i,(name,dep) in enumerate([('CubicFiveCountsA','CubicFiveCountsCore'),('CubicFiveCountsB','CubicFiveCountsA'),('CubicFiveCounts','CubicFiveCountsB')]):
 sub=s[parts[i]:parts[i+1] if i<2 else len(s)]
 if i<2:
  k=[41,82][i]
  sub=sub.replace(f'private theorem group6_{k} ',f'public theorem group6_{k} ')+'end '+n+'\n'
 (d/(name+'.lean')).write_text(f'module\n\npublic import {dep}\n\nnamespace {n}\n\n'+sub)
