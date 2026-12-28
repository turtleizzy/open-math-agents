import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Integral norm and divisibility criterion for a pure cubic plane. -/
namespace ThreeCubesResearch.Dec27GE.Pure

def D (a c : ℤ) := a*c
def K (a c r s : ℤ) := a^2*s^3-c^2*r^3
def U (a c r s t x y : ℤ) := t*(a*s^2*x-c*r^2*y)
def V (a c r s x y : ℤ) := a*s*y-c*r*x
def X (a c r s t u v : ℤ) := a*s*u+t*c*r^2*v
def Y (a c r s t u v : ℤ) := c*r*u+t*a*s^2*v
def Z (a c r s t u v : ℤ) := -(t^2*r*s*u+D a c*v)

variable {a c r s t : ℤ} (h : a+c=t^3) (k : c*r^3+a*s^3=D a c)

theorem parameters (a b r s t : ℤ) (ht : t≠0) (hr : a*b=t^3*r^3)
    (hs : (t^3-a)*(t^3-b)=t^3*s^3) :
    (t^3-a)*r^3+a*s^3=D a (t^3-a) ∧
    K a (t^3-a) r s=D a (t^3-a)*(a-b) := by
  unfold D K
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    linear_combination -(t^3-a)*hr-a*hs
  · apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    linear_combination (t^3-a)^2*hr-a^2*hs

include h k in
theorem forward (x y z : ℤ) (hp : r*x+s*y+t*z=0) :
    (U a c r s t x y)^3+D a c*(V a c r s x y)^3=
        t^3*D a c*K a c r s*(x^3+y^3+z^3) := by
  have he : (r*x+s*y)^3= -t^3*z^3 := by
    rw [show r*x+s*y= -(t*z) by linear_combination hp]
    ring
  have e : t^3*(x^3+y^3+z^3)=t^3*(x^3+y^3)-(r*x+s*y)^3 := by
    linear_combination he
  rw [show t^3*D a c*K a c r s*(x^3+y^3+z^3)=
      D a c*K a c r s*(t^3*(x^3+y^3+z^3)) by ring,e]
  unfold U V
  rw [mul_pow,←h]
  unfold K D
  unfold D at k
  linear_combination -(c^3*r^3*y^3+c^2*a*r^3*x^3+c^2*a*r^3*y^3+
    3*c^2*a*r^2*s*x^2*y-3*c*a^2*r*s^2*x*y^2-c*a^2*s^3*x^3-
    c*a^2*s^3*y^3-a^3*s^3*x^3)*k

include h k in
theorem inverse (x y z : ℤ) (hp : r*x+s*y+t*z=0) :
    let u := U a c r s t x y
    let v := V a c r s x y
    X a c r s t u v=t*K a c r s*x ∧
    Y a c r s t u v=t*K a c r s*y ∧
    Z a c r s t u v=t*K a c r s*z := by
  dsimp only [U,V,X,Y,Z]
  constructor
  · unfold K
    ring
  constructor
  · unfold K
    ring
  · unfold K
    linear_combination -(a^2*s^3-c^2*r^3)*hp+
       (a*r*s^3*x-c*r^3*s*y)*h+(-c*r*x+a*s*y)*k

include h k in
theorem direct (u v : ℤ) :
    let x := X a c r s t u v
    let y := Y a c r s t u v
    let z := Z a c r s t u v
    U a c r s t x y=t*K a c r s*u ∧ V a c r s x y=t*K a c r s*v ∧
    r*x+s*y+t*z=0 := by
  dsimp only [U,V,X,Y,Z,K]
  constructor
  · ring
  constructor
  · ring
  · linear_combination r*s*u*h+t*v*k

include h k in
theorem criterion (ht : t≠0) (hd : K a c r s≠0) (m : ℤ) :
    (∃ x y z : ℤ, r*x+s*y+t*z=0 ∧ x^3+y^3+z^3=m) ↔
      ∃ u v : ℤ, u^3+D a c*v^3=t^3*D a c*K a c r s*m ∧
        t*K a c r s ∣ X a c r s t u v ∧
        t*K a c r s ∣ Y a c r s t u v ∧
        t*K a c r s ∣ Z a c r s t u v := by
  constructor
  · rintro ⟨x,y,z,hp,rfl⟩
    obtain ⟨hx,hy,hz⟩ := inverse h k x y z hp
    exact ⟨_,_,forward h k x y z hp,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
  · rintro ⟨u,v,hm,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    have hn := mul_ne_zero ht hd
    obtain ⟨hu,hv,hp⟩ := direct h k u v
    have e : r*x+s*y+t*z=0 := by
      apply mul_left_cancel₀ hn
      linear_combination hp-r*hx-s*hy-t*hz
    refine ⟨x,y,z,e,?_⟩
    have hg : U a c r s t x y=u := by
      apply mul_left_cancel₀ hn
      unfold U at hu ⊢
      linear_combination hu-t*a*s^2*hx+t*c*r^2*hy
    have hj : V a c r s x y=v := by
      apply mul_left_cancel₀ hn
      unfold V at hv ⊢
      linear_combination hv-a*s*hy+c*r*hx
    have hh := forward h k x y z e
    rw [hg,hj,hm] at hh
    have hac : D a c≠0 := by
      intro bad
      rw [bad] at k
      unfold D at bad
      unfold K at hd
      apply hd
      rcases mul_eq_zero.mp bad with ha|hc
      · rw [ha] at k ⊢
        linear_combination -c*k
      · rw [hc] at k ⊢
        linear_combination a*k
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ht) hac) hd) hh.symm

end ThreeCubesResearch.Dec27GE.Pure
#print axioms ThreeCubesResearch.Dec27GE.Pure.parameters
#print axioms ThreeCubesResearch.Dec27GE.Pure.forward
#print axioms ThreeCubesResearch.Dec27GE.Pure.inverse
#print axioms ThreeCubesResearch.Dec27GE.Pure.direct
#print axioms ThreeCubesResearch.Dec27GE.Pure.criterion
