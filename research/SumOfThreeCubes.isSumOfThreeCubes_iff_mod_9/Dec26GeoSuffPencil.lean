import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Tangent directions in the pencil z = t (x+y) + s through a fixed point.
The starting point has integral numerators and a denominator prime to three.
We test the new common denominator after one ordinary tangent intersection. -/

namespace ThreeCubesResearch.GeoSuffPencil

open ZMod

def clearsAtThree (a b c d : ℤ) : Prop :=
  ∃ e : ℤ, ¬ 3 ∣ e ∧ d ∣ e*a ∧ d ∣ e*b ∧ d ∣ e*c

theorem polar {x y z p q g h r : ℤ}
    (hδ : x-y=g*h)
    (hr : q*(x^2-x*y+y^2)+p*z^2=g*r) :
    x^2*(q*x*h-r)+y^2*(q*y*h+r)+z^2*(p*(x+y)*h)=0 ∧
    p*((q*x*h-r)+(q*y*h+r))=q*(p*(x+y)*h) := by
  constructor
  · linear_combination -(x+y)*r*hδ+(x+y)*h*hr
  · ring

theorem tangent_identity (x y z i j l d : ℤ)
    (hd : i^3+j^3+l^3=3*d) (ht : x^2*i+y^2*j+z^2*l=0) :
    let b := x*i^2+y*j^2+z*l^2
    (d*x-b*i)^3+(d*y-b*j)^3+(d*z-b*l)^3=(x^3+y^3+z^3)*d^3 := by
  intro b
  linear_combination -b^3*hd-3*d^2*b*ht

theorem divide_cube_sum (i j l : ℤ) (hs : (i:ZMod 3)+j+l=0) :
    ∃ d : ℤ, i^3+j^3+l^3=3*d ∧ (d:ZMod 3)=i*j*l := by
  obtain ⟨a,ha⟩ := (intCast_zmod_eq_zero_iff_dvd (i+j+l) 3).mp (by
    push_cast
    exact hs)
  refine ⟨a*(i^2+j^2+l^2-i*j-j*l-l*i)+i*j*l,?_,?_⟩
  · linear_combination (i^2+j^2+l^2-i*j-j*l-l*i)*ha
  · have row : ∀ u v w : ZMod 3, u+v+w=0 →
        u^2+v^2+w^2-u*v-v*w-w*u=0 := by decide
    push_cast
    rw [row i j l hs, mul_zero, zero_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem residue_directions :
    ∀ x p q h r g : ZMod 3, x ≠ 0 →
      (p ≠ 0 ∨ q ≠ 0) → (h ≠ 0 ∨ r ≠ 0) → g*h=0 →
      q*x^2+p*x^2=g*r →
      let i := q*x*h-r
      let j := q*x*h+r
      let l := p*(x+x)*h
      i+j+l=0 ∧ (r=0 ↔ i*j*l≠0) ∧
        (r≠0 → (x*i^2+x*j^2+x*l^2)*(i-j)≠0) := by decide

theorem denominator_test (x y z i j l d : ℤ)
    (hd : (d:ZMod 3)=i*j*l)
    (hbad : (i:ZMod 3)*j*l=0 →
      ((x:ZMod 3)*i^2+y*j^2+z*l^2)*(i-j)≠0) :
    let b := x*i^2+y*j^2+z*l^2
    clearsAtThree (d*x-b*i) (d*y-b*j) (d*z-b*l) d ↔ (i:ZMod 3)*j*l≠0 := by
  intro b
  constructor
  · rintro ⟨e,he,hi,hj,_⟩ hz
    have he' : (e:ZMod 3) ≠ 0 := mt (intCast_zmod_eq_zero_iff_dvd e 3).mp he
    have hd' : (d:ZMod 3) = 0 := hd.trans hz
    have hd3 := (intCast_zmod_eq_zero_iff_dvd d 3).mp hd'
    have hb := (intCast_zmod_eq_zero_iff_dvd _ 3).mpr (hd3.trans (dvd_sub hj hi))
    push_cast at hb
    rw [hd'] at hb
    have hzero : (e:ZMod 3)*((x*i^2+y*j^2+z*l^2:ℤ):ZMod 3)*((i:ZMod 3)-j)=0 := by
      change (e:ZMod 3)*b*((i:ZMod 3)-j)=0
      linear_combination hb
    push_cast at hzero
    rw [mul_assoc] at hzero
    have cancel : ∀ u v : ZMod 3, u ≠ 0 → u*v=0 → v=0 := by decide
    exact hbad hz (cancel _ _ he' hzero)
  · intro h
    exact ⟨d, mt (intCast_zmod_eq_zero_iff_dvd d 3).mpr (hd ▸ h),
      dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

/-- Divide x−y and q(x²−xy+y²)+pz² by their common 3-part g.
The third intersection is integral at 3 precisely when the second
quantity had strictly larger 3-adic valuation. -/
theorem slope_criterion (x y z p q g h r : ℤ)
    (hxy : (x:ZMod 3)=y) (hxz : (x:ZMod 3)=z) (hx : (x:ZMod 3)≠0)
    (hpq : (p:ZMod 3)≠0 ∨ (q:ZMod 3)≠0)
    (hhr : (h:ZMod 3)≠0 ∨ (r:ZMod 3)≠0)
    (hδ : x-y=g*h) (hr : q*(x^2-x*y+y^2)+p*z^2=g*r) :
    let i := q*x*h-r
    let j := q*y*h+r
    let l := p*(x+y)*h
    let b := x*i^2+y*j^2+z*l^2
    ∃ d : ℤ, i^3+j^3+l^3=3*d ∧
      (d*x-b*i)^3+(d*y-b*j)^3+(d*z-b*l)^3=(x^3+y^3+z^3)*d^3 ∧
      (clearsAtThree (d*x-b*i) (d*y-b*j) (d*z-b*l) d ↔ 3 ∣ r) := by
  intro i j l b
  have gh := congrArg (fun a : ℤ => (a:ZMod 3)) hδ
  have gr := congrArg (fun a : ℤ => (a:ZMod 3)) hr
  push_cast at gh gr
  rw [←hxy,sub_self] at gh
  rw [←hxy,←hxz] at gr
  have row := residue_directions x p q h r g hx hpq hhr gh.symm
    (by linear_combination gr)
  have step :
      (i:ZMod 3)+j+l=0 ∧ ((r:ZMod 3)=0 ↔ (i:ZMod 3)*j*l≠0) ∧
        ((r:ZMod 3)≠0 → ((x:ZMod 3)*i^2+y*j^2+z*l^2)*(i-j)≠0) := by
    dsimp [i,j,l]
    push_cast
    rw [←hxy,←hxz]
    exact row
  obtain ⟨d,hd,hd'⟩ := divide_cube_sum i j l step.1
  have ht : x^2*i+y^2*j+z^2*l=0 := by
    dsimp [i,j,l]
    linear_combination -(x+y)*r*hδ+(x+y)*h*hr
  refine ⟨d,hd,tangent_identity x y z i j l d hd ht,?_⟩
  exact (denominator_test x y z i j l d hd' (fun hz =>
    step.2.2 (fun e => step.2.1.mp e hz))).trans
      (step.2.1.symm.trans (intCast_zmod_eq_zero_iff_dvd _ _))

variable {R : Type*} [CommRing R]

theorem short_model (a b z s t u n : R) (hp : u*z=t*(a+b)+s)
    (hn : a^3+b^3+z^3=n) :
    let L := a+b
    let M := u^3*n-s^3
    let X := 12*(u^2*n-s^2*z)
    let Y := 36*M*(a-b)
    Y^2*L=X^3-432*n*s*t^2*u*X*L^2-432*(M^2+4*n*(n*u^3+s^3)*t^3)*L^3 := by
  intro L M X Y
  have hf : L*(L^2+3*(a-b)^2)=4*(n-z^3) := by
    dsimp [L]
    linear_combination 4*hn
  have ht : L*t=u*z-s := by dsimp [L]; linear_combination -hp
  have hr :
      X^3-432*n*s*t^2*u*X*L^2-432*(M^2+4*n*(n*u^3+s^3)*t^3)*L^3 =
        X^3-432*n*s*(L*t)^2*u*X-432*(M^2*L^3+4*n*(n*u^3+s^3)*(L*t)^3) := by ring
  rw [hr,ht]
  dsimp [Y,X,M]
  linear_combination 432*(u^3*n-s^3)^2*hf

theorem tangent_factor (n s z : R) :
    (n-s^2*z)^2-n*s*(z-s)^2=(n-s^3)*(n-s*z^2) := by ring

theorem boundary_mark (n s t r : R) (hr : 3*r^2+1+4*t^3=0) :
    let X := -12*s^2*t
    let Y := 36*(n-s^3)*r
    let A := -432*n*s*t^2
    let B := -432*((n-s^3)^2+4*n*(n+s^3)*t^3)
    let l := -6*s*t^2
    Y^2=X^3+A*X+B ∧ 2*Y*l=(3*X^2+A)*r ∧
    (1+4*t^3)*(l^2-3*X*r^2)=36*s^2*t*(1+t^3)*r^2 := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · linear_combination 432*(n-s^3)^2*hr
  · ring
  · linear_combination 36*s^2*t^4*hr

def correction (p r d : R) : R := p*(p^2*d^2+3*p*r*d+3*r^2)

theorem plane_factor (n p q r x y z : R) (hp : q*z=p*(x+y)+r) :
    q^3*n-r^3=(x+y)*(q^3*(x^2-x*y+y^2)+correction p r (x+y))+
      q^3*(n-(x^3+y^3+z^3)) := by
  unfold correction
  linear_combination ((q*z)^2+q*z*(p*(x+y)+r)+(p*(x+y)+r)^2)*hp

theorem plane_integral_iff (n p q r : ℤ) (hq : q ≠ 0) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n ∧ q*z=p*(x+y)+r) ↔
    ∃ d e w z : ℤ, q^3*n-r^3=d*e ∧ q*z=p*d+r ∧ 2 ∣ d+w ∧
      4*e=q^3*(d^2+3*w^2)+4*correction p r d := by
  constructor
  · rintro ⟨x,y,z,hn,hp⟩
    refine ⟨x+y,q^3*(x^2-x*y+y^2)+correction p r (x+y),x-y,z,?_,hp,⟨x,?_⟩,?_⟩
    · rw [plane_factor n p q r x y z hp,hn,sub_self,mul_zero,add_zero]
    · ring
    · ring
  · rintro ⟨d,e,w,z,hd,hp,⟨x,hx⟩,he⟩
    let y := d-x
    have hxy : x+y=d := by dsimp [y]; ring
    have hw : x-y=w := by dsimp [y]; linear_combination -hx
    rw [←hxy,←hw] at he
    rw [←hxy] at hd hp
    have he' : e=q^3*(x^2-x*y+y^2)+correction p r (x+y) := by
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination he
    refine ⟨x,y,z,?_,hp⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 hq)
    rw [he'] at hd
    linear_combination plane_factor n p q r x y z hp-hd

#print axioms plane_integral_iff
#print axioms plane_factor
#print axioms boundary_mark
#print axioms tangent_factor
#print axioms polar
#print axioms tangent_identity
#print axioms divide_cube_sum
#print axioms residue_directions
#print axioms denominator_test
#print axioms slope_criterion
#print axioms short_model
end ThreeCubesResearch.GeoSuffPencil
