import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A moving pair sum from the Davenport pair of degrees nine and six. -/
namespace ThreeCubesResearch.MAMovingSum
section
variable {R : Type*} [CommRing R]

def P (d : R) := 2*d^4+12*d^3+42*d^2+70*d+63
def Q (d : R) := d^3+4*d^2+10*d+6
def f (d : R) := 4*d^2+13*d+32

theorem gap (d : R) : d*P d^2-4*Q d^3 = -27*f d := by
  unfold P Q f
  ring

theorem moving (d b : R) :
    (9*d+b^3*P d)^3+(9*d-b^3*P d)^3+(-6*b^2*Q d)^3 =
     1458*(d^3-b^6*f d) := by
  linear_combination 54*b^6*gap d

theorem free_scale (d b c u : R) (h : 3*d*b^2=c^3*u) :
    d^3+3*d*(b*P u)^2+4*(-c*Q u)^3=d^3-27*c^3*f u := by
  linear_combination P u^2*h + c^3*gap u

theorem fourth_power (d b h t u : R)
    (hd : d=36*b^5*t^4+h) (hu : 9*u=b*d*t^2) :
    d^3+3*d*(b^2*t*P u)^2+4*(-(3*b)*Q u)^3=
      h*d^2-1053*b^4*d*t^2-23328*b^3 := by
  rw [free_scale d (b^2*t) (3*b) u (by linear_combination -3*b^3*hu)]
  unfold f
  linear_combination d^2*hd - (36*b^3*(9*u+b*d*t^2)+1053*b^3)*hu

theorem residue (d n b : R) (h : 4*n=d^3-b^6*f d) :
    41*d+416-64*n=(16*b^6-4*d+13)*f d := by
  unfold f at *
  linear_combination -16*h

def A (u : R) :=
  let v := (4*u)^6
  63+280*v+672*v^2+768*v^3+512*v^4

def B (u : R) :=
  let v := (4*u)^6
  3+20*v+32*v^2+32*v^3

theorem special (u : R) :
    (-9*(4*u)^4+u*A u)^3+(-9*(4*u)^4-u*A u)^3+(3*B u)^3 =
      729*(6656*u^6+1) := by
  unfold A B
  ring

def P4 (d : R) := d^4+24*d^3+336*d^2+2240*d+8064
def Q3 (d : R) := d^3+16*d^2+160*d+384

theorem shifted (u : R) :
    let d := 16*(12*u)^6+13
    (d+6*u^3*P4 d)^3+(d-6*u^3*P4 d)^3+(-6*u^2*Q3 d)^3 =
      1312*(12*u)^6+4394 := by
  unfold P4 Q3
  ring
end

private theorem div_A : ∀ v : ZMod 9, A v=0 := by decide +kernel
private theorem div_B : ∀ v : ZMod 3, B v=0 := by decide +kernel

theorem family (u : ℤ) :
    ∃ x y z : ℤ, x+y= -2*(4*u)^4 ∧ x^3+y^3+z^3=6656*u^6+1 := by
  have ha : (9:ℤ) ∣ A u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (A u) 9).mp
    unfold A
    push_cast
    exact div_A _
  have hb : (3:ℤ) ∣ B u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (B u) 3).mp
    unfold B
    push_cast
    exact div_B _
  obtain ⟨a,h⟩ := ha
  obtain ⟨b,j⟩ := hb
  have r := special u
  rw [h,j] at r
  refine ⟨-(4*u)^4+u*a,-(4*u)^4-u*a,b,by ring,?_⟩
  apply mul_left_cancel₀ (show (729:ℤ)≠0 by decide)
  linear_combination r

#print axioms gap
#print axioms moving
#print axioms free_scale
#print axioms fourth_power
#print axioms residue
#print axioms special
#print axioms shifted
#print axioms family
end ThreeCubesResearch.MAMovingSum
