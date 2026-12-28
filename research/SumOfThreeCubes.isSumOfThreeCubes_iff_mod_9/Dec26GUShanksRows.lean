import Dec26GUShanksPath

/-! Packaging the long reciprocal rows with a free multiplier on r. -/
namespace ThreeCubesResearch.GUShanks
open GURec

def depth (j : ℕ) := 24*j+6

structure Row (n d w : ℤ) (j : ℕ) (p : State ℤ) (R L : ℤ) : Prop where
  tall : Tall p
  first : p.a=n
  second : p.b=n*d^3
  terminal_x : (p.go (depth j)).x=w^3+(p.go (depth j)).a*(p.go (depth j)).b
  terminal_y : (p.go (depth j)).y=w
  terminal_l : w=4 → (p.go (depth j)).l%2=1
  level : L*R*p.x=d^3*R^3+p.x^3+n
  exchange : R*p.y=p.x^3+n
  trace : n*d^3*R=p.l*p.x-p.y^2
  prim : IsCoprime R p.x
  left : IsCoprime R n
  right : IsCoprime p.x (n*d^3)
  large : (depth j:ℤ)<p.x
  square : p.x^2<R

variable {n d w : ℤ}

theorem rows (hn : n≠0) (hd : 0<d) (hu : Use n (n*d^3) w) (j : ℕ) :
    ∃ (p : State ℤ) (R L : ℤ), Row n d w j p R L := by
  let q : State ℤ := ⟨n,n*d^3,1,1,0⟩
  have hp : 0<q.a*q.b := by
    change 0<n*(n*d^3)
    rw [← mul_assoc,← sq]
    positivity
  have e : depth j=3*(8*j+2) := by unfold depth; omega
  have t := Use.many (p:=q) hu hp (8*j+2)
  rw [←e] at t
  obtain ⟨l,u,par⟩ := tail t.1 t.2
  have hw : 0<w := by rcases hu with e|⟨e,_⟩ <;> omega
  have hq : q.b≠0 := right_ne_zero_of_mul hp.ne'
  obtain ⟨⟨a,b,g,z,m⟩,h,ea,eb,ht,hg⟩ := pull (p:=q) hn hq (depth j) u rfl rfl
  change a=n at ea
  change b=n*d^3 at eb
  subst a b
  obtain ⟨R,L,level,ex,el,em,cp,cn,lt,_⟩ := back hn (pow_ne_zero 3 hd.ne') h
  have tr : n*d^3*R=m*g-z^2 := by
    linear_combination -d^3*R*ex-z*el+g*em
  refine ⟨_,R,L,h,rfl,rfl,?_,?_,?_,level,ex,tr,cp,cn,h.first.of_mul_right_right,?_,lt⟩
  · rw [ht]
  · rw [ht]
  · rw [ht];exact par
  change w^3+_+(depth j:ℤ)≤g at hg
  change (depth j:ℤ)<g
  have ht0 := t.2
  have pw : 0<w^3 := by positivity
  omega

#print axioms rows
end ThreeCubesResearch.GUShanks
