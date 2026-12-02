module

public import SectionDegreeBound
import PolynomialSectionNorm
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A three-cube section of the indeterminate over the rationals cannot
have a linear pair sum through the common zero. -/

namespace ThreeCubesResearch.PolynomialLinearPair

open Polynomial
open SectionDegreeBound

private theorem obstruction {V w : ℚ[X]} {k : ℚ} (hk : k≠0) (hV : V≠0) (hw : w≠0)
    (eqn : 3*C k*V^2+4*X^2*w^3=4-X^2*C k^3) : False := by
  have ev (t : ℚ) : 3*k*(V.eval t)^2+4*t^2*(w.eval t)^3=4-t^2*k^3 := by
    simpa using congrArg (eval t) eqn
  have z := ev 0
  norm_num at z
  have v0 : V.eval 0≠0 := by intro bad; norm_num [bad] at z
  obtain ⟨hv,hw'⟩ := degree_bound (C_ne_zero.mpr hk) hV hw eqn
  rw [natDegree_C] at hv hw'
  by_cases low : V.natDegree≤1
  · obtain ⟨c,a,ha⟩ := exists_eq_X_add_C_of_natDegree_le_one low
    have d := congrArg (fun p : ℚ[X] => p.derivative.eval 0) eqn
    simp [derivative_mul,derivative_pow,ha] at d
    have an : a≠0 := by simpa [ha] using v0
    have cc : c=0 := (d.resolve_left hk).resolve_left an
    have v := ev 1
    simp [ha,cc] at v z
    apply PolynomialSectionNorm.cube_ne_two (-2*w.eval 1/k)
    rw [div_pow,div_eq_iff (pow_ne_zero _ hk)]; linear_combination -2*v+2*z
  have edv : (3*C k*V^2).natDegree=2*V.natDegree := by
    rw [mul_assoc,natDegree_mul (by norm_num) (mul_ne_zero (C_ne_zero.mpr hk) (pow_ne_zero _ hV)),
      natDegree_mul (C_ne_zero.mpr hk) (pow_ne_zero _ hV),natDegree_C,natDegree_pow]; simp
  have edw : (4*X^2*w^3).natDegree=2+3*w.natDegree := by
    rw [mul_assoc,natDegree_mul (by norm_num) (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hw)),
      natDegree_X_pow_mul 2 (pow_ne_zero _ hw),natDegree_pow]; simp; omega
  have edg : ((4:ℚ[X])-X^2*C k^3).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    apply natDegree_mul_le.trans; simp [natDegree_pow]
  have eqd : (3*C k*V^2).natDegree=(4*X^2*w^3).natDegree := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with lt|gt
    · have e := natDegree_add_eq_right_of_natDegree_lt lt
      rw [eqn,edw] at e; omega
    · have e := natDegree_add_eq_left_of_natDegree_lt gt
      rw [eqn,edv] at e; omega
  obtain ⟨H,hH,e,dH⟩ := linear_quotient hV hw eqn
  obtain ⟨m,em⟩ := natDegree_eq_zero.mp (show H.natDegree=0 by omega)
  have hm : m≠0 := by intro zero; apply hH; simpa [zero] using em.symm
  let a := w.coeff 0
  let p := w.coeff 1
  let b := w.coeff 2
  have db : w.natDegree=2 := by omega
  have nz : b≠0 := by simpa [b,← db] using leadingCoeff_ne_zero.mpr hw
  have poly : w=C a+C p*X+C b*X^2 := by
    simpa [Finset.sum_range_succ,a,p,b] using w.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  have pv (t : ℚ) : V.eval t*m= -8*a-20*p*t-32*b*t^2+3*k^3*p*t^3+6*k^3*b*t^4 := by
    have ee := congrArg (eval t) e
    rw [←em,poly] at ee
    simp [derivative_mul,derivative_pow] at ee
    linear_combination -ee
  have F (t : ℚ) : 3*k*(-8*a-20*p*t-32*b*t^2+3*k^3*p*t^3+6*k^3*b*t^4)^2+
      m^2*(4*t^2*(a+p*t+b*t^2)^3-4+t^2*k^3)=0 := by
    have E := ev t
    rw [poly] at E
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow] at E
    rw [←pv]; linear_combination m^2*E
  have cons : m^2=48*k*a^2 := by linear_combination -(F 0)/4
  have ha : a≠0 := by intro zero; rw [zero] at cons; simp [hm] at cons
  -- The linear coefficient of the degree-eight polynomial F vanishes.
  have ep : 960*k*a*p=0 := by
    linear_combination (F (-4)-F 4)/280 + 4*(F 3-F (-3))/105 + (F (-2)-F 2)/5 + 4*(F 1-F (-1))/5
  have pp : p=0 := (mul_eq_zero.mp ep).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hk) ha)
  rw [pp] at F
  -- F is now even; its coefficient of t^6 vanishes.
  have e6 : (12*m^2*a-1152*k^4)*b^2=0 := by
    linear_combination -(F 4)/1440+(F 3)/120-13*(F 2)/360+29*(F 1)/360-5*(F 0)/96
  have er := (mul_eq_zero.mp e6).resolve_right (pow_ne_zero _ nz)
  rw [cons] at er
  have e3 := (mul_eq_zero.mp (show k*(a^3-2*k^3)=0 by linear_combination er/576)).resolve_left hk
  apply PolynomialSectionNorm.cube_ne_two (a/k)
  rw [div_pow,div_eq_iff (pow_ne_zero _ hk)]; linear_combination e3

/-- A pair sum proportional to the variable, together with a vanishing third
coordinate, contradicts the three-cube identity in rational polynomials. -/
public theorem no_linear_pair {f g h : ℚ[X]} {k : ℚ} (hk : k≠0) (hs : f+g=X*C k)
    (eqn : f^3+g^3+h^3=X) (hz : h.eval 0=0) : False := by
  obtain ⟨w,hw⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero h).trans hz)
  have e : 3*C k*(f-g)^2+4*X^2*w^3=4-X^2*C k^3 := by
    apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
    rw [hw] at eqn
    linear_combination 4*eqn-(3*(f-g)^2+(f+g)^2+(f+g)*(X*C k)+(X*C k)^2)*hs
  have t := congrArg (eval 0) e
  have hV : f-g≠0 := by intro zero; norm_num [zero] at t
  by_cases hw0 : w=0
  · rw [hw0] at e
    simp only [zero_pow (by decide : 3≠0),mul_zero,add_zero] at e
    have E (t : ℚ) := congrArg (eval t) e
    simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_C,eval_ofNat] at E
    have ek : 0<k := by nlinarith [E 0,sq_nonneg ((f-g).eval 0)]
    have ee := E (2*(k+1)/k^2)
    have pos := mul_nonneg (by linarith : (0:ℚ)≤3*k) (sq_nonneg ((f-g).eval (2*(k+1)/k^2)))
    field_simp at ee
    nlinarith [mul_nonneg pos (sq_nonneg k),sq_nonneg k]
  exact obstruction hk hV hw0 e

/-- For the two equal higher degrees, their pair sum cannot have degree one. -/
public theorem pair_degree_ne_one {f g h : ℚ[X]} (eqn : f^3+g^3+h^3=X)
    (heq : g.natDegree=f.natDegree) (hlt : h.natDegree<f.natDegree) :
    (f+g).natDegree≠1 := by
  intro hd
  obtain ⟨k,a,ha⟩ := exists_eq_X_add_C_of_natDegree_le_one hd.le
  have hz := (PolynomialSectionNorm.common_zero eqn heq hlt).1
  have e := congrArg (eval 0) eqn
  simp only [eval_add,eval_pow,eval_X,hz] at e
  have ee : f.eval 0= -g.eval 0 := (show Odd 3 by decide).pow_injective (by linear_combination e)
  have sop := congrArg (eval 0) ha
  simp [ee] at sop
  have hk : k≠0 := by intro bad; rw [ha,bad] at hd; simp at hd
  have hpa : f+g=X*C k := by
    rw [ha]; have zero : a=0 := by linear_combination -sop
    rw [zero,C_0,add_zero,mul_comm]
  exact no_linear_pair hk hpa eqn hz

end ThreeCubesResearch.PolynomialLinearPair
