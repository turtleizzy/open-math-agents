import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Algebraic part of the asymmetric triple-point test, including the residue disks at 7.
The Mordell–Weil bound and the p-adic argument are proved separately in the companion note. -/
namespace ThreeCubesResearch.AsymmetricPellTriple

def eliminant (A B : ℚ) : ℚ :=
  A^3 + 8*A^2 + (-24*B^2-48*B+8)*A + 64*B^3-384*B^2-192*B

/-- The two equations express proportionality of the restricted quadratic forms. -/
theorem triple_eliminant (v k t : ℚ) (hk : k ≠ 0) (hst : k-2*t ≠ 0)
    (hn : k^3+6*v^2+2 ≠ 0)
    (hsz : -3*(k^2-4*t^2)*(k^4+8*k*v^2)-6*(k-2*t)*(2*k^2*(1-v^2))=0)
    (hss : (-1-3*v^2-4*t^3)*(k^4+8*k*v^2)-6*(k-2*t)*(1+2*v^2-3*v^4)=0) :
    eliminant (k^3) (v^2) = 0 := by
  have ht : -3*k*(k-2*t) * (2*t*(k^3+8*v^2)+k*(k^3+4*v^2+4))=0 := by
    linear_combination hsz
  have hz := (mul_eq_zero.1 ht).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hk) hst)
  have h : k*(k^3+6*v^2+2)*eliminant (k^3) (v^2) =
      (2*(k^3+8*v^2)^2)*((-1-3*v^2-4*t^3)*(k^4+8*k*v^2)-6*(k-2*t)*(1+2*v^2-3*v^4)) := by
    unfold eliminant
    linear_combination
      (4*k*(k^3+8*v^2)^2*t^2 - 2*k^2*(k^3+8*v^2)*(k^3+4*v^2+4)*t +
       k^3*(k^3+4*v^2+4)^2 - 12*(k^3+8*v^2)*(1+2*v^2-3*v^4))*hz
  exact (mul_eq_zero.1 (h.trans (by rw [hss,mul_zero]))).resolve_left (mul_ne_zero hk hn)

/-- Intersect the singular plane cubic with a line through its node. -/
theorem line_coordinates (A B t : ℚ) (hb : B≠1) (h : eliminant A B=0)
    (line : A+6*B+2=t*(B-1)) :
    B*(t^3-18*t^2+84*t-8)=(t+2)*(t^2-4*t-4) ∧
    A*(t^3-18*t^2+84*t-8)=8*(t+2)*(t^2-8*t+4) := by
  have ha : A=t*(B-1)-6*B-2 := by linarith
  subst A
  have hf : (B-1)^2*(B*(t^3-18*t^2+84*t-8)-(t+2)*(t^2-4*t-4))=0 := by
    unfold eliminant at h
    linear_combination h
  have hh := (mul_eq_zero.1 hf).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hb))
  exact ⟨sub_eq_zero.1 hh,by linear_combination (t-6)*hh⟩

theorem admissible_disks7 : ∀ x v k : ZMod 7,
    v^2*(x^3-9*x^2+21*x-1)=(x+1)*(x^2-2*x-1) →
    k^3*(x^3-9*x^2+21*x-1)=8*(x+1)*(x^2-4*x+1) →
    x=0 ∨ x=3 ∨ x=6 := by decide +kernel

/-- The repeated-coordinate vertex condition maps to the Mordell curve Y²=X³+1. -/
theorem diagonal_mordell (k t : ℚ)
    (h : (2-4*t^3)*k^4-12*k^2*t^2+6*k-12*t=0) :
    (2*k^3+3)^2=(2*(k^2*t+1))^3+1 := by
  linear_combination 2*k^2*h

/-- The positive comparison family on the cube target 1. -/
def conic (x y : ℤ) : ℤ := (x-y)^2-85*(x+y)^2+64*(x+y)-16
def moveX (x y : ℤ) : ℤ := 19504*x+15687*y-6624
def moveY (x y : ℤ) : ℤ := -15687*x-12617*y+5328

theorem conic_move (x y : ℤ) : conic (moveX x y) (moveY x y)=conic x y := by
  unfold conic moveX moveY
  ring

theorem conic_cubes (x y m : ℤ) (h : conic x y=0) :
    (m*x)^3+(m*y)^3+(m*(1-4*(x+y)))^3=m^3 := by
  unfold conic at h
  have e : 4*((m*x)^3+(m*y)^3+(m*(1-4*(x+y)))^3-m^3)=0 := by
    linear_combination 3*m^3*(x+y)*h
  omega

#print axioms triple_eliminant
#print axioms line_coordinates
#print axioms admissible_disks7
#print axioms diagonal_mordell
#print axioms conic_move
#print axioms conic_cubes
end ThreeCubesResearch.AsymmetricPellTriple
