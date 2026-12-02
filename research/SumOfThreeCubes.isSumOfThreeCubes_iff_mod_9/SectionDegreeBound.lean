module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A derivative bounds the degree of three-cube sections of the
indeterminate in terms of their pair sum. -/

namespace ThreeCubesResearch.SectionDegreeBound

open Polynomial

private theorem regular_derivative (p : ℚ[X]) :
    (X*p.derivative).natDegree ≤ p.natDegree := by
  by_cases hp : p.natDegree=0
  · simp [derivative_of_natDegree_zero hp,hp]
  · have h := natDegree_derivative_lt hp
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

public noncomputable def obstruction (w G : ℚ[X]) :=
  w*(X*G.derivative)-(2*w+3*(X*w.derivative))*G

private theorem obstruction_degree (w G : ℚ[X]) :
    (obstruction w G).natDegree ≤ w.natDegree+G.natDegree := by
  have h (n : ℕ) (p : ℚ[X]) : ((n : ℚ[X])*p).natDegree ≤ p.natDegree :=
    natDegree_mul_le.trans (by simp)
  unfold obstruction
  apply (natDegree_sub_le _ _).trans (max_le _ _)
  · exact natDegree_mul_le_of_le le_rfl (regular_derivative G)
  · exact natDegree_mul_le_of_le (natDegree_add_le_of_degree_le (h 2 w)
      ((h 3 _).trans (regular_derivative w))) le_rfl

private theorem obstruction_nonzero {w G : ℚ[X]} (hw : w≠0) (hG : G.eval 0≠0) :
    obstruction w G ≠ 0 := by
  obtain ⟨q,he,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd w hw 0
  let m := w.rootMultiplicity 0
  change w=(X-C 0)^m*q at he
  simp only [map_zero,sub_zero] at he hq
  have hq0 : q.eval 0≠0 := by simpa [X_dvd_iff,coeff_zero_eq_eval_zero] using hq
  have deriv (j : ℕ) : (X:ℚ[X])*(X^j).derivative=(j:ℚ[X])*X^j := by
    cases j with
    | zero => simp
    | succ j => rw [derivative_pow_succ,pow_succ]; simp; ring
  have hD : X*w.derivative=X^m*((m:ℚ[X])*q+X*q.derivative) := by
    rw [he,derivative_mul]
    linear_combination q*deriv m
  intro bad
  have eqn : X^m*(q*(X*G.derivative)-(2*q+3*((m:ℚ[X])*q+X*q.derivative))*G)=0 := by
    unfold obstruction at bad
    rw [hD,he] at bad; linear_combination bad
  have eq := (mul_eq_zero.mp eqn).resolve_left (pow_ne_zero _ X_ne_zero)
  have at0 := congrArg (eval 0) eq
  simp only [eval_add, eval_mul, eval_sub, eval_natCast,eval_X,
    eval_ofNat,eval_zero,zero_mul, mul_zero,add_zero,zero_sub,neg_eq_zero] at at0
  rcases mul_eq_zero.mp at0 with hp|hp
  · have eq1 : (2+3*(m:ℚ))*q.eval 0=0 := by linear_combination hp
    exact (show (2+3*(m:ℚ)) ≠ 0 by positivity) ((mul_eq_zero.mp eq1).resolve_right hq0)
  · exact hG hp

public theorem divisor {R V w G : ℚ[X]} (h : 3*R*V^2+4*X^2*w^3=G) :
    V ∣ obstruction w G := by
  have hd := congrArg derivative h
  simp only [map_add,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,
    zero_mul,zero_add,mul_one] at hd
  norm_num at hd
  rw [map_ofNat,map_ofNat] at hd
  refine ⟨3*(X*w*R.derivative*V+2*R*(X*w*V.derivative)-(2*w+3*(X*w.derivative))*R*V),?_⟩
  unfold obstruction
  linear_combination -(w*X)*hd+(2*w+3*(X*w.derivative))*h

private theorem coeff_euler (p : ℚ[X]) (i : ℕ) :
    (X*p.derivative).coeff i=i*p.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring

/-- Exact Taylor identity for the differential quotient used in the
elimination. The coefficients on its left have no unknown of later index. -/
public theorem quotient_coeff {V H w G : ℚ[X]}
    (e : w*(X*G.derivative)-(2*w+3*(X*w.derivative))*G=V*H) (i : ℕ) :
    ∑ x ∈ Finset.antidiagonal i,
        ((x.2:ℚ)-2-3*x.1)*w.coeff x.1*G.coeff x.2 =
      (V*H).coeff i := by
  rw [← e,coeff_sub,coeff_mul,coeff_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [coeff_euler,coeff_add]
  change _ = _ - ((C (2:ℚ)*w).coeff _ + (C (3:ℚ)*(X*w.derivative)).coeff _)*_
  rw [coeff_C_mul,coeff_C_mul,coeff_euler]
  ring

/-- In the quadratic pair-sum case the quotient has degree at most
two. Keeping this quotient allows the Taylor coefficients of the original
polynomials to be recovered in increasing order. -/
public theorem quotient_of_normalized {V w G : ℚ[X]} {B : ℚ} (hV : V≠0) (hw : w≠0)
    (eqn : (1-X)*V^2+4*X^2*w^3=G)
    (hG : G=4-C (B/27)*X^2*(1-X)^3) :
    ∃ H : ℚ[X], H≠0 ∧
      w*(X*G.derivative)-(2*w+3*(X*w.derivative))*G=V*H ∧
      V.natDegree+H.natDegree≤w.natDegree+5 := by
  have hg0 : G.eval 0≠0 := by rw [hG]; norm_num [div_eq_mul_inv]
  have hd : G.natDegree≤5 := by
    rw [hG]
    apply (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    change (C (B/27)*X^2*(1-X)^3).natDegree ≤ 2+3
    apply natDegree_mul_le_of_le (m:=2) (n:=3)
    · apply le_trans natDegree_mul_le; simp
    · rw [natDegree_pow]
      have he : ((1:ℚ[X])-X).natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
      omega
  have h : (3:ℚ[X])*(C (1/3)*(1-X))*V^2 +4*X^2*w^3=G := by
    have e : (3:ℚ[X])*C (1/3)=1 := by
      change C (3:ℚ)*C (1/3)=1
      rw [← map_mul]; norm_num
    linear_combination eqn+(1-X)*V^2*e
  obtain ⟨H,eH⟩ := divisor h
  have hn := obstruction_nonzero hw hg0
  have hH : H≠0 := by intro e; exact hn (by simpa [e] using eH)
  refine ⟨H,hH,eH,?_⟩
  have hle := obstruction_degree w G
  rw [eH,natDegree_mul hV hH] at hle
  omega

/-- When the pair sum is linear, the denominator of this logarithmic
 derivative has degree at most two. -/
public theorem linear_quotient {V w : ℚ[X]} {k : ℚ} (hV : V≠0) (hw : w≠0)
    (eqn : 3*C k*V^2+4*X^2*w^3=4-X^2*C k^3) :
    ∃ H : ℚ[X], H≠0 ∧
      w*(X*(4-X^2*C k^3).derivative)-(2*w+3*(X*w.derivative))*(4-X^2*C k^3)=V*H ∧
      V.natDegree+H.natDegree≤w.natDegree+2 := by
  let G : ℚ[X] := 4-X^2*C k^3
  have h0 : G.eval 0≠0 := by simp [G]
  have dG : G.natDegree≤2 := by
    dsimp [G]
    apply (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    apply natDegree_mul_le.trans; simp [natDegree_pow]
  obtain ⟨H,e⟩ := divisor eqn
  have hn := obstruction_nonzero hw h0
  have hH : H≠0 := by intro z; apply hn; simpa [G,z] using e
  refine ⟨H,hH,e,?_⟩
  have d := obstruction_degree w G
  change obstruction w G=V*H at e
  rw [e,natDegree_mul hV hH] at d; omega

public theorem degree_bound {R V w : ℚ[X]} (hR : R≠0) (hV : V≠0) (hw : w≠0)
    (eqn : 3*R*V^2+4*X^2*w^3=4-X^2*R^3) :
    V.natDegree≤10*R.natDegree+4 ∧ w.natDegree≤7*R.natDegree+2 := by
  let G : ℚ[X] := 4-X^2*R^3
  have hG : G.eval 0≠0 := by simp [G]
  have gd : G.natDegree ≤ 2+3*R.natDegree := by
    dsimp [G]
    apply (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    rw [natDegree_X_pow_mul 2 (pow_ne_zero _ hR),natDegree_pow]; omega
  have vbound := (natDegree_le_of_dvd (divisor eqn) (obstruction_nonzero hw hG)).trans
    (obstruction_degree w G)
  have ldeg : (3*R*V^2).natDegree=R.natDegree+2*V.natDegree := by
    rw [mul_assoc,natDegree_mul (by norm_num : (3:ℚ[X])≠0) (mul_ne_zero hR (pow_ne_zero _ hV)),
      natDegree_mul hR (pow_ne_zero _ hV),natDegree_pow]; simp
  have rdeg : (4*X^2*w^3).natDegree=2+3*w.natDegree := by
    rw [mul_assoc,natDegree_mul (by norm_num : (4:ℚ[X])≠0) (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hw)),
      natDegree_X_pow_mul 2 (pow_ne_zero _ hw),natDegree_pow]; simp; omega
  change 3*R*V^2+4*X^2*w^3=G at eqn
  by_cases hd : (3*R*V^2).natDegree=(4*X^2*w^3).natDegree
  · omega
  · rcases lt_or_gt_of_ne hd with lt|gt
    · have h := natDegree_add_eq_right_of_natDegree_lt lt
      rw [eqn,rdeg] at h; omega
    · have h := natDegree_add_eq_left_of_natDegree_lt gt
      rw [eqn,ldeg] at h; omega

/-- For a polynomial section with the indicated common zero, the degree
of the difference is bounded solely in terms of the degree of the sum. -/
public theorem section_bound {f g h R : ℚ[X]} (hR : R≠0) (hV : f-g≠0) (hh : h≠0) (hz : h.eval 0=0)
    (hs : f+g=X*R) (he : f^3+g^3+h^3=X) :
    (f-g).natDegree ≤ 10*R.natDegree+4 ∧ h.natDegree ≤ 7*R.natDegree+3 := by
  obtain ⟨w,hw⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero h).trans hz)
  have hw0 : w≠0 := by intro bad; apply hh; simpa [bad] using hw
  have eqn : 3*R*(f-g)^2+4*X^2*w^3=4-X^2*R^3 := by
    apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
    rw [hw] at he
    linear_combination 4*he-(3*(f-g)^2+(f+g)^2+(f+g)*(X*R)+(X*R)^2)*hs
  obtain ⟨a,b⟩ := degree_bound hR hV hw0 eqn
  refine ⟨a,?_⟩
  rw [hw,natDegree_mul X_ne_zero hw0,natDegree_X]
  omega

public theorem quadratic_candidates {f g h R : ℚ[X]} (hR : R.natDegree=1)
    (hV : f-g≠0) (hh : h≠0) (hz : h.eval 0=0) (hs : f+g=X*R)
    (he : f^3+g^3+h^3=X) (hhigh : 2<(f-g).natDegree) :
    (f-g).natDegree=5 ∨ (f-g).natDegree=8 ∨ (f-g).natDegree=11 ∨ (f-g).natDegree=14 := by
  have hR0 : R≠0 := by intro e; simp [e] at hR
  have hb := (section_bound hR0 hV hh hz hs he).1
  have eqn : 3*R*(f-g)^2*X+(4:ℚ[X])*h^3=4*X-(X*R)^3 := by
    linear_combination 4*he-(3*(f-g)^2+(f+g)^2+(f+g)*(X*R)+(X*R)^2)*hs
  have L : (3*R*(f-g)^2*X).natDegree=2+2*(f-g).natDegree := by
    rw [natDegree_mul_X (mul_ne_zero (mul_ne_zero (by norm_num) hR0) (pow_ne_zero _ hV)),natDegree_mul (mul_ne_zero (by norm_num) hR0) (pow_ne_zero _ hV),
      natDegree_mul (by norm_num : (3:ℚ[X])≠0) hR0,natDegree_pow,hR]; simp; omega
  have H : ((4:ℚ[X])*h^3).natDegree=3*h.natDegree := by
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ hh),natDegree_pow]; simp
  have G : ((4:ℚ[X])*X-(X*R)^3).natDegree≤6 := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      simp [natDegree_pow,natDegree_mul X_ne_zero hR0,hR]
  have ed : (3*R*(f-g)^2*X).natDegree=((4:ℚ[X])*h^3).natDegree := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with hl|hr
    · have e := natDegree_add_eq_right_of_natDegree_lt hl
      rw [eqn] at e; omega
    · have e := natDegree_add_eq_left_of_natDegree_lt hr
      rw [eqn] at e; omega
  omega

end ThreeCubesResearch.SectionDegreeBound
