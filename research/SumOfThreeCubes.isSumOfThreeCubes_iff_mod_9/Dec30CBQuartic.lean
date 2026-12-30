import Dec30CBRecover

/-! An explicit quartic in the output pair sum, with a single linear formula for the difference. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2100000

variable {n a b c d u v g x y z : ℤ}

variable {h w m s t : ℤ}

def coef {R : Type*} [CommRing R] (t d m h : R) := 2*t*h^2+(d-t^2)*h-4*m

def quartic {R : Type*} [CommRing R] (t d m h : R) :=
  3*coef t d m h^2-4*d*h*(4*m-h^3)

theorem expand {R : Type*} [CommRing R] (t d m h : R) :
    quartic t d m h = 4*(d+3*t^2)*h^4+12*t*(d-t^2)*h^3+
      (3*(d-t^2)^2-48*t*m)*h^2+(24*t^2-40*d)*m*h+48*m^2 := by
  unfold quartic coef
  ring

theorem qt_iff (hd : d≠0) (hh : h≠0) :
    h^3+3*h*w^2=4*m ∧ (h-t)^2+3*w^2+2*d*w=d^2 ↔
    quartic t (d^2) m h=0 ∧ 2*d*h*w=coef t (d^2) m h := by
  have e : h^3+3*h*w^2-4*m =
      h*((h-t)^2+3*w^2+2*d*w-d^2)+coef t (d^2) m h-2*d*h*w := by
    unfold coef
    ring
  constructor
  · rintro ⟨i,j⟩
    have q : 2*d*h*w=coef t (d^2) m h := by linear_combination e-i+h*j
    refine ⟨?_,q⟩
    rw [quartic,← q]
    linear_combination 4*d^2*h*i
  rintro ⟨f,q⟩
  rw [quartic,← q] at f
  have i : h^3+3*h*w^2=4*m := by
    apply mul_left_cancel₀ (show 4*d^2*h≠0 by positivity)
    linear_combination f
  refine ⟨i,?_⟩
  apply mul_left_cancel₀ hh
  linear_combination i-e+q

theorem Rank.qt (w : Rank a b d s x y z) (e : x^3+y^3+z^3=n)
    (ab : a≠b) (xy : x+y≠0) :
    quartic (a+b) ((a-b)^2) (n*s^3-d^3) (s*(x+y))=0 ∧
    2*(a-b)*(s*(x+y))*(s*(x-y))=coef (a+b) ((a-b)^2) (n*s^3-d^3) (s*(x+y)) := by
  apply (qt_iff (sub_ne_zero.mpr ab) (mul_ne_zero w.nz xy)).mp
  refine ⟨?_,?_⟩
  · rw [← w.last]
    linear_combination 4*s^3*e
  linear_combination -4*w.det

theorem boundary {R : Type*} [CommRing R] (c h : R) :
    quartic (-1) (1-4*c) (-c) h=16*(c*h-3*c-h)*(3*c*h-c-h^3) := by
  unfold quartic coef
  ring

theorem homogeneous {R : Type*} [CommRing R] (q t d m h : R) :
    quartic (q*t) (q^2*d) (q^3*m) (q*h)=q^6*quartic t d m h := by
  unfold quartic coef
  ring

#print axioms qt_iff
#print axioms Rank.qt
#print axioms boundary
#print axioms homogeneous

end ThreeCubesResearch.Bridge
