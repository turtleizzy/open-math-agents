import Mathlib

/-! A cubic algebra basis for the total-plane equation.
In basis (1,U,V) the original marks are u=U+c and v=V+b. -/

namespace ThreeCubesResearch.ID.Basis

structure Table where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  p : ℤ
  q : ℤ

namespace Table

variable (t : Table)

def P := t.c+t.p
def Q := t.b+t.q

def X (s : ℤ) := t.b*(2*s-t.a-2*t.c-t.b)-t.q*t.P
def Y (s : ℤ) := t.c*(2*s-t.d-2*t.b-t.c)-t.p*t.Q
def G (s : ℤ) := (t.p*t.q+t.b*t.c)*(2*s-t.c-t.b)+t.b*t.p*t.d+
  t.c*t.q*t.a-(t.b+t.c)*t.p*t.q

def Good (s k : ℤ) : Prop := t.X s=0 ∧ t.Y s=0 ∧ t.G s=k
def Regular : Prop := t.b≠0 ∧ t.c≠0

abbrev Row := ℤ × ℤ × ℤ
def mul (x y : Row) : Row :=
  (x.1*y.1-t.p*t.d*x.2.1*y.2.1-t.q*t.a*x.2.2*y.2.2+
      t.p*t.q*(x.2.1*y.2.2+x.2.2*y.2.1),
   x.1*y.2.1+x.2.1*y.1+t.a*x.2.1*y.2.1+t.q*x.2.2*y.2.2,
   x.1*y.2.2+x.2.2*y.1+t.p*x.2.1*y.2.1+t.d*x.2.2*y.2.2)

theorem comm (x y : Row) : t.mul x y=t.mul y x := by
  apply Prod.ext
  · dsimp only [mul];ring
  apply Prod.ext <;> dsimp only [mul] <;> ring

theorem left_id (x : Row) : t.mul (1,0,0) x=x := by simp [mul]

theorem distrib (x y z : Row) : t.mul x (y+z)=t.mul x y+t.mul x z := by
  simp only [mul,Prod.mk_add_mk,Prod.mk.injEq,Prod.fst_add,Prod.snd_add]
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 1000000 in
theorem assoc (x y z : Row) : t.mul (t.mul x y) z=t.mul x (t.mul y z) := by
  apply Prod.ext
  · dsimp only [mul];ring
  apply Prod.ext <;> dsimp only [mul] <;> ring

theorem product (s : ℤ) :
    t.mul (t.mul (t.c,1,0) (t.b,0,1)) (2*s-t.c-t.b,-1,-1) =
      (t.G s,t.X s,t.Y s) := by
  simp only [mul,G,X,Y,P,Q,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem relation (s : ℤ) :
    t.b*t.c*t.G s-t.P*t.Q*(2*s*t.b*t.c-t.b^2*t.P-t.c^2*t.Q)=
      -t.c^2*t.q*t.X s-t.b^2*t.p*t.Y s := by
  unfold G X Y P Q
  ring

theorem divides {s k : ℤ} (hg : t.Good s k) :
    t.b ∣ t.P*t.Q ∧ t.c ∣ t.P*t.Q := by
  constructor
  · refine ⟨2*s-t.a-2*t.c-t.b+t.P,?_⟩
    unfold Q
    have h := hg.1
    unfold X at h
    linear_combination -h
  refine ⟨2*s-t.d-2*t.b-t.c+t.Q,?_⟩
  unfold P
  have h := hg.2.1
  unfold Y at h
  linear_combination -h

theorem boundary (s k : ℤ) :
    Good ⟨k+2*s-2,0,1,2*s,-1,1⟩ s k := by
  simp only [Good,X,Y,G,P,Q]
  constructor
  · ring
  constructor <;> ring

#print axioms comm
#print axioms left_id
#print axioms distrib
#print axioms assoc
#print axioms product
#print axioms relation
#print axioms divides
#print axioms boundary

end Table
end ThreeCubesResearch.ID.Basis
