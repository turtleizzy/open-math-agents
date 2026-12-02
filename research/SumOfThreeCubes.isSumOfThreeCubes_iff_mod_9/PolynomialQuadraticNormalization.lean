module

public import PolynomialSectionFiber
import PolynomialSectionNorm
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Denumerable
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The change of variable used by the external quadratic elimination. -/

namespace ThreeCubesResearch.PolynomialQuadraticNormalization

open Polynomial

/-- Normalize the two roots of the quadratic pair sum to zero and one,
and normalize the constant coefficient of the pair difference to two. -/
public theorem normalize {f g h : ℚ[X]} (eqn : f^3+g^3+h^3=X)
    (heq : g.natDegree=f.natDegree) (hlt : h.natDegree<f.natDegree)
    (hd : (f+g).natDegree=2) :
    ∃ B : ℚ, B≠0 ∧ ∃ V W : ℚ[X], V.eval 0=2 ∧ V.natDegree=(f-g).natDegree ∧
      W.natDegree+1=h.natDegree ∧
      (1-X)*V^2+4*X^2*W^3=4-C (B/27)*X^2*(1-X)^3 := by
  let a := f.eval 0
  have hz := (PolynomialSectionNorm.common_zero eqn heq hlt).1
  have e0 := congrArg (eval 0) eqn
  simp only [eval_add,eval_pow,eval_X,hz] at e0
  have g0 : g.eval 0= -a := (show Odd 3 by decide).pow_injective (by dsimp [a]; linear_combination e0)
  let k := (f+g).coeff 1
  let c := (f+g).coeff 2
  have cne : c≠0 := by
    have ne : f+g≠0 := by intro bad; simp [bad] at hd
    change (f+g).coeff 2≠0; rw [←hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ne
  have sum : f+g=C k*X+C c*X^2 := by
    have ss := (f+g).as_sum_range_C_mul_X_pow' (n:=3) (by omega)
    have zero : (f+g).coeff 0=0 := by rw [coeff_zero_eq_eval_zero,eval_add,g0]; change a+ -a=0; ring
    simpa only [k,c,Finset.sum_range_succ,Finset.sum_range_zero,zero,zero_add,C_0,zero_mul,
      Nat.reduceAdd,pow_one] using ss
  have slope := PolynomialSectionFiber.slope eqn (a:=a) rfl g0 hz
  rw [sum] at slope
  simp [derivative_mul,derivative_pow] at slope
  have ha : a≠0 := by intro bad; simp [bad] at slope
  have ak : k=1/(3*a^2) := by rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))]; linear_combination slope
  have hk : k≠0 := by intro bad; simp [bad] at slope
  let r := h.eval (-k/c)
  have er : r^3= -k/c := PolynomialSectionFiber.quadratic_root eqn sum cne
  have hr : r≠0 := by intro e; exact (div_ne_zero (neg_ne_zero.mpr hk) cne) (by simpa [e] using er.symm)
  have he3 : c*r^3= -k := by rw [er]; field_simp
  have hh : h≠0 := by intro bad; apply hr; simp [r,bad]
  obtain ⟨w,hw⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero h).trans hz)
  have hne : w≠0 := by intro zero; apply hh; simpa [zero] using hw
  let P := C (r^3)*X
  let V := C a⁻¹*(f-g).comp P
  let W := C (r^2)*w.comp P
  have dp : P.natDegree=1 := by rw [show P=C (r^3)*X from rfl,natDegree_C_mul_of_isUnit (pow_ne_zero 3 hr).isUnit,natDegree_X]
  refine ⟨(r/a)^6,pow_ne_zero _ (div_ne_zero hr ha),V,W,?_,?_,?_,?_⟩
  · simp only [V,P,eval_mul,eval_C,eval_X,eval_comp,mul_zero,eval_sub,g0]
    change a⁻¹*(a- -a)=2; field_simp [ha]; ring
  · dsimp only [V]; rw [natDegree_C_mul_of_isUnit (inv_ne_zero ha).isUnit,natDegree_comp,dp,mul_one]
  · dsimp only [W]; rw [natDegree_C_mul_of_isUnit (pow_ne_zero 2 hr).isUnit,natDegree_comp,dp,hw,natDegree_mul X_ne_zero hne,natDegree_X,mul_one]; omega
  apply mul_left_cancel₀ (show (X:ℚ[X])≠0 from X_ne_zero)
  apply Polynomial.funext
  intro t
  let s := r^3*t
  have E := congrArg (eval s) eqn
  simp only [eval_pow,eval_add,eval_X] at E
  have S := congrArg (eval s) sum
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_pow] at S
  have S' : f.eval s+g.eval s=k*s*(1-t) := by rw [S]; dsimp [s]; linear_combination (r^3*t^2)*he3
  have H : h.eval s=s*w.eval s := by rw [hw]; simp
  let d := f.eval s-g.eval s
  have Z : 3*(k*s*(1-t))*d^2+4*(s*w.eval s)^3+(k*s*(1-t))^3=4*s := by
    rw [←S',←H]; dsimp [d]; linear_combination 4*E
  change eval t (X*((1-X)*V^2+4*X^2*W^3))=eval t (X*(4-C ((r/a)^6/27)*X^2*(1-X)^3))
  simp only [V,W,P,eval_add,eval_sub,eval_mul,eval_one,eval_ofNat,eval_pow,eval_X,eval_C,eval_comp]
  change t*((1-t)*(a⁻¹*d)^2+4*t^2*(r^2*w.eval s)^3)=t*(4-(r/a)^6/27*t^2*(1-t)^3)
  rw [ak] at Z
  dsimp only [s] at Z ⊢
  linear_combination (norm := (field_simp [hr,ha]; ring)) Z/r^3

end ThreeCubesResearch.PolynomialQuadraticNormalization
