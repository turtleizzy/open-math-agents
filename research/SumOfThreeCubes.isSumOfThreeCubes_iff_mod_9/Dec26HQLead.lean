import Dec26HQClass
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots

/-! Degree and leading terms in the original pair norm equation. -/
namespace ThreeCubesResearch.QuarticTrace
open Polynomial

/-- Z is the negative of the third coordinate. S and W will be the sum and
difference of the two remaining coordinates. -/
def Equation (n P : ℚ) (Z S W : ℚ[X]) : Prop :=
  ∀ t : ℚ, 3*P*(W.eval t)^2+P*(S.eval t)^2=4*((Z.eval t)^3+n)

variable {P n : ℚ} {Z S W : ℚ[X]}

theorem leading (h : Equation n P Z S W) (hp : P≠0) (hz : Z.natDegree=4)
    (hs : S.natDegree≤3) :
    W.natDegree=6 ∧ 3*P*W.leadingCoeff^2=4*Z.leadingCoeff^3 := by
  let Q := C (4*n)-C P*S^2
  have he : C (3*P)*W^2=C 4*Z^3+Q := by
    apply Polynomial.funext
    intro t
    simp only [Q,eval_mul,eval_C,eval_pow,eval_add,eval_sub]
    linear_combination h t
  have hd : Q.natDegree≤6 := by
    have hb := natDegree_sub_le (C (4*n)) (C P*S^2)
    rw [natDegree_C_mul hp,natDegree_pow,natDegree_C] at hb
    unfold Q
    omega
  have h4 : (C 4*Z^3).natDegree=12 := by
    rw [natDegree_C_mul (by decide : (4:ℚ)≠0),natDegree_pow,hz]
  have hw := congrArg natDegree he
  rw [natDegree_C_mul (by positivity),natDegree_pow,
    natDegree_add_eq_left_of_natDegree_lt (by omega : Q.natDegree<(C 4*Z^3).natDegree),
    h4] at hw
  have hw6 : W.natDegree=6 := by omega
  refine ⟨hw6,?_⟩
  have hm := congrArg (fun V : ℚ[X] => V.coeff 12) he
  change (C (3*P)*W^2).coeff 12=(C 4*Z^3+Q).coeff 12 at hm
  rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (show Q.natDegree<12 by omega),
    add_zero,show (W^2).coeff 12=W.leadingCoeff^2 from by
      rw [←show (W^2).natDegree=12 by rw [natDegree_pow,hw6],coeff_natDegree,leadingCoeff_pow],
    show (Z^3).coeff 12=Z.leadingCoeff^3 from by
      rw [←show (Z^3).natDegree=12 by rw [natDegree_pow,hz],coeff_natDegree,leadingCoeff_pow]] at hm
  exact hm

theorem depressed (hz : Z.natDegree=4) :
    ∃ u a b c : ℚ, ∀ t : ℚ, Z.eval (t+u)=Z.leadingCoeff*base a b c t := by
  have hn : Z.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h
    rw [h,natDegree_zero] at hz
    omega)
  let L := Z.leadingCoeff
  let u := -Z.coeff 3/(4*L)
  let a := (Z.coeff 2+3*u*Z.coeff 3+6*u^2*L)/(2*L)
  let b := (Z.coeff 1+2*u*Z.coeff 2+3*u^2*Z.coeff 3+4*u^3*L)/L
  refine ⟨u,a,b,Z.eval u/L-a^2,fun t => ?_⟩
  rw [eval_eq_sum_range' (show Z.natDegree<5 by omega),
    eval_eq_sum_range' (show Z.natDegree<5 by omega) u]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
  rw [show Z.coeff 4=Z.leadingCoeff from hz ▸ coeff_natDegree]
  unfold base a b L
  unfold u L
  field_simp
  ring

theorem cubic_form (hc : S.natDegree≤3) (u A : ℚ) :
    ∃ e f l j : ℚ, ∀ t, S.eval (t+u)/A=short e f l j t := by
  refine ⟨S.coeff 3/A,(S.coeff 2+3*u*S.coeff 3)/A,
    (S.coeff 1+2*u*S.coeff 2+3*u^2*S.coeff 3)/A,S.eval u/A,fun t => ?_⟩
  rw [eval_eq_sum_range' (show S.natDegree<4 by omega),
    eval_eq_sum_range' (show S.natDegree<4 by omega) u]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,short]
  ring

#print axioms leading
#print axioms depressed
end ThreeCubesResearch.QuarticTrace
