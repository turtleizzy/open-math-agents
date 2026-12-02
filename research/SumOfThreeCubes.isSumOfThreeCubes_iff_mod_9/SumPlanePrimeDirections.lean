import Mathlib
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Lines with a fixed ratio of two pair sums on the plane x+y+z=s.
Signed denominators on such a line are the roots of a depressed cubic.
Two distinct real roots give a uniform bound for the target. -/
namespace ThreeCubesResearch.SumPlanePrimeDirections
open SumOfThreeCubes

def eqn {R : Type*} [CommRing R] (s a b k d : R) := k*d^3-2*s*d+(a+b)

theorem third {R : Type*} [CommRing R] [IsDomain R] {s a b k d e : R}
    (de : d≠e) (hd : eqn s a b k d=0) (he : eqn s a b k e=0) :
    2*s=k*(d^2+d*e+e^2) ∧ a+b=k*d*e*(d+e) ∧ eqn s a b k (-(d+e))=0 := by
  dsimp [eqn] at *
  have diff : (d-e)*(k*(d^2+d*e+e^2)-2*s)=0 := by linear_combination hd-he
  have lin := (mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr de)
  exact ⟨by linear_combination -lin,by linear_combination hd-d*lin,
    by linear_combination hd-(2*d+e)*lin⟩

theorem point {R : Type*} [Field R] {s a b k d : R} (dn : d≠0) (root : eqn s a b k d=0) :
    (s-a/d)+(s-b/d)+(s-k*d^2)=s ∧
    (s-a/d)^3+(s-b/d)^3+(s-k*d^2)^3=s^3-3*a*b*k := by
  have h : a/d+b/d+k*d^2=2*s := by
    dsimp [eqn] at root
    field_simp
    linear_combination root
  constructor
  · linear_combination -h
  · have c : s-k*d^2=a/d+b/d-s := by linear_combination -h
    rw [c]
    calc _ = s^3-3*(a/d)*(b/d)*(2*s-a/d-b/d) := by ring
         _ = _ := by rw [show 2*s-a/d-b/d=k*d^2 by linear_combination -h];field_simp

theorem integral_third {s a b k d e : ℤ} (de : d≠e) (non : d+e≠0)
    (hd : eqn s a b k d=0) (he : eqn s a b k e=0)
    (clear : d+e∣a) : IsSumOfThreeCubes (s^3-3*a*b*k) := by
  obtain ⟨_,sum,root⟩ := third de hd he
  have both : d+e∣a+b := ⟨k*d*e,by rw [sum,mul_comm]⟩
  obtain ⟨u,hu⟩ := clear
  obtain ⟨v,hv⟩ := (dvd_add_right (show d+e∣a from ⟨u,hu⟩)).mp both
  refine ⟨s+u,s+v,s-k*(d+e)^2,?_⟩
  have add : -u-v+k*(d+e)^2=2*s := by
    apply mul_left_cancel₀ non
    dsimp [eqn] at root
    rw [hu,hv] at root
    linear_combination -root
  rw [hu,hv]
  have c : s-k*(d+e)^2 = -u-v-s := by linear_combination -add
  rw [c]
  linear_combination -(3*u*v)*add

private theorem discriminant (d e : ℝ) :
    27*(d*e*(d+e))^2 ≤ 4*(d^2+d*e+e^2)^3 := by
  have id : 4*(d^2+d*e+e^2)^3-27*(d*e*(d+e))^2=((d-e)*(2*d+e)*(d+2*e))^2 := by ring
  linarith only [id,sq_nonneg ((d-e)*(2*d+e)*(d+2*e))]

theorem size {s a b k d e : ℝ} (kp : 0<k) (de : d≠e)
    (hd : eqn s a b k d=0) (he : eqn s a b k e=0) :
    k^3*(d^2+d*e+e^2)^3 ≤ 72*(s^3-3*a*b*k) := by
  obtain ⟨ss,su,_⟩ := third de hd he
  have dsc := mul_le_mul_of_nonneg_left (discriminant d e) (show 0≤k^3 by positivity)
  have sq := mul_nonneg (sq_nonneg (a-b)) kp.le
  have sm : (2*s)^3=(k*(d^2+d*e+e^2))^3 := congrArg (fun z : ℝ => z^3) ss
  have sp : (a+b)^2*k=(k*d*e*(d+e))^2*k := congrArg (fun z : ℝ => z^2*k) su
  nlinarith only [sm,sp,sq,dsc]

#print axioms third
#print axioms point
#print axioms integral_third
#print axioms size
end ThreeCubesResearch.SumPlanePrimeDirections
