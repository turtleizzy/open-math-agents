import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A binary cubic with three directions of value one.
The induced cubic order contains two explicit units. -/

namespace ThreeCubesResearch.Dec27GE.Units

variable {R : Type*} [CommRing R]

def F (a b K s t : R) := s^3+K*t*(t-a*s)*(t+b*s)
def f (a b K r : R) := r^3+K*(1-a*r)*(1+b*r)
def A (r x y z : R) := x+y*r+z*r^2

def symN (p q r x y z : R) :=
  x^3+p*x^2*y+q*x*y^2+r*y^3+(p^2-2*q)*x^2*z+(p*q-3*r)*x*y*z+
    p*r*y^2*z+(q^2-2*p*r)*x*z^2+q*r*y*z^2+r^2*z^3

def N (a b K x y z : R) :=
  symN (K*a*b) (K*(b-a)) (-K) x y z

theorem transfer {a b u v w : R} (h : u+v+w=0) (g : v*a-w*b=2) (s t : R) :
    (s+u*t)^3+(s+v*(t-a*s))^3+(s+w*(t+b*s))^3=F a b (3*u*v*w) s t := by
  let x := s+u*t
  let y := s+v*(t-a*s)
  let z := s+w*(t+b*s)
  have e : x+y+z=s := by
    unfold x y z
    linear_combination t*h-s*g
  have d : x^3+y^3+z^3=s^3+3*(x-s)*(y-s)*(z-s) := by
    rw [←e]
    ring
  change x^3+y^3+z^3=_
  rw [d]
  unfold x y z F
  ring

theorem via_sum (a b K s t : R) : N a b K s (-t) 0=F a b K s t := by
  unfold N symN F
  ring

theorem first_unit (a b K : R) : N a b K 1 (-a) 0=1 := by
  rw [via_sum]
  simp [F]

theorem second_unit (a b K : R) : N a b K 1 b 0=1 := by
  unfold N symN
  ring

theorem inv_first (a b K t : R) (h : f a b K t=0) :
    (1-a*t)*A t (1-K*a^3) (a-K*a^3*b) (a^2)=1 := by
  unfold A
  unfold f at h
  linear_combination -a^3*h

theorem inv_second (a b K t : R) (h : f a b K t=0) :
    (1+b*t)*A t (1+K*b^3) (-b-K*b^3*a) (b^2)=1 := by
  unfold A
  unfold f at h
  linear_combination b^3*h

structure Roots (a b K p q r : R) : Prop where
  sum : p+q+r=K*a*b
  pairs : p*q+p*r+q*r=K*(b-a)
  prod : p*q*r= -K

theorem product {a b K p q r : R} (h : Roots a b K p q r) (x y z : R) :
    N a b K x y z=A p x y z*A q x y z*A r x y z := by
  unfold N
  rw [←h.sum,←h.pairs,←h.prod]
  unfold symN A
  ring

theorem from_roots {a b K p q r : ℝ} (hp : f a b K p=0)
    (hq : f a b K q=0) (hne : p≠q) (hr : r=K*a*b-p-q) :
    Roots a b K p q r := by
  have hs : p+q+r=K*a*b := by linarith
  unfold f at hp hq
  have he : p*q+p*r+q*r=K*(b-a) := by
    rw [hr]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hq-hp
  refine ⟨hs,he,?_⟩
  linear_combination hp-p^2*hs+p*he

theorem third {a b K p q r : ℝ} (h : Roots a b K p q r) : f a b K r=0 := by
  unfold f
  linear_combination r^2*h.sum-r*h.pairs+h.prod

def Img (p q r X Y Z : ℝ) : Prop :=
    ∃ x y z : ℤ, A p x y z=X ∧ A q x y z=Y ∧ A r x y z=Z

variable {p q r X Y Z : ℝ}
theorem Img.add {U V W : ℝ} (i : Img p q r X Y Z) (j : Img p q r U V W) :
    Img p q r (X+U) (Y+V) (Z+W) := by
  obtain ⟨x,y,z,rfl,rfl,rfl⟩ := i
  obtain ⟨u,v,w,rfl,rfl,rfl⟩ := j
  refine ⟨x+u,y+v,z+w,?_,?_,?_⟩ <;> unfold A <;> push_cast <;> ring

theorem Img.scale (i : Img p q r X Y Z) (c : ℤ) :
    Img p q r (c*X) (c*Y) (c*Z) := by
  obtain ⟨x,y,z,rfl,rfl,rfl⟩ := i
  refine ⟨c*x,c*y,c*z,?_,?_,?_⟩ <;> unfold A <;> push_cast <;> ring

variable {a b K : ℤ} (hp : f (a:ℝ) b K p=0) (hq : f (a:ℝ) b K q=0)
    (hr : f (a:ℝ) b K r=0)

include hp hq hr in
theorem Img.step (i : Img p q r X Y Z) : Img p q r (p*X) (q*Y) (r*Z) := by
  obtain ⟨x,y,z,rfl,rfl,rfl⟩ := i
  have aux (t : ℝ) (ht : f (a:ℝ) b K t=0) :
      A t ((-K*z:ℤ):ℝ) ((x+K*(a-b)*z:ℤ):ℝ) ((y+K*a*b*z:ℤ):ℝ)=t*A t x y z := by
    unfold A
    push_cast
    unfold f at ht
    linear_combination -(z:ℝ)*ht
  exact ⟨_,_,_,aux p hp,aux q hq,aux r hr⟩

include hp hq hr in
theorem Img.mul (i : Img p q r X Y Z) (u v w : ℤ) :
    Img p q r (A p u v w*X) (A q u v w*Y) (A r u v w*Z) := by
  have j := i.step hp hq hr
  have k := j.step hp hq hr
  convert ((i.scale u).add (j.scale v)).add (k.scale w) using 1 <;> unfold A <;> ring

end ThreeCubesResearch.Dec27GE.Units
#print axioms ThreeCubesResearch.Dec27GE.Units.transfer
#print axioms ThreeCubesResearch.Dec27GE.Units.via_sum
#print axioms ThreeCubesResearch.Dec27GE.Units.first_unit
#print axioms ThreeCubesResearch.Dec27GE.Units.second_unit
#print axioms ThreeCubesResearch.Dec27GE.Units.inv_first
#print axioms ThreeCubesResearch.Dec27GE.Units.inv_second
#print axioms ThreeCubesResearch.Dec27GE.Units.product
#print axioms ThreeCubesResearch.Dec27GE.Units.from_roots
#print axioms ThreeCubesResearch.Dec27GE.Units.third
#print axioms ThreeCubesResearch.Dec27GE.Units.Img.mul
