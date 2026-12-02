import UniformRichmondCurve
import UniformEndpoints
import SpliceShape

/-! A single finite exceptional set of Richmond scales suffices for all
coordinate inequalities and for the two endpoint denominators to differ. -/
namespace ThreeCubesResearch.UniformRichmond
open Polynomial CubicPath UniformEndpoints UniformFiberBezout

private noncomputable def nums (k : ℤ) : Fin 3 → ℤ[X] :=
  ![X^9+C (k^3), C (3*k)*X^6-X^9-C (k^3),C (3*k)*X^6-C (3*k^2)*X^3]

private theorem nums_eq (d k : ℤ) (i : Fin 3) :
    curve (C d) (C k) X 1 i.castSucc=nums k i := by
  fin_cases i <;> simp [curve,nums] <;> ring

private theorem independent_nums (k : ℤ) (hk : k≠0) : LinearIndependent ℤ (nums k) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  rw [Fin.sum_univ_three] at h
  have coef (m : ℕ) := congrArg (fun a : ℤ[X] => a.coeff m) h
  have a := coef 3
  have b := coef 6
  have c := coef 9
  have n0 : nums k 0=X^9+C (k^3) := rfl
  have n1 : nums k 1=C (3*k)*X^6-X^9-C (k^3) := rfl
  have n2 : nums k 2=C (3*k)*X^6-C (3*k^2)*X^3 := rfl
  simp only [n0,n1,n2,coeff_smul,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C,coeff_zero,
    smul_eq_mul] at a b c
  norm_num at a b c
  have z : f 2=0 := a.resolve_right hk
  have y : f 1=0 := by
    rw [z] at b
    apply (mul_eq_zero.mp (show f 1*(3*k)=0 by linear_combination b)).resolve_right (mul_ne_zero (by decide) hk)
  have x : f 0=0 := by rw [y] at c; linear_combination c
  intro i; fin_cases i <;> assumption

private theorem sq_different {R : Type*} [CommRing R] [IsDomain R] {I : Type*} {f : I → R}
    (li : LinearIndependent ℤ f) {i j : I} (ne : i≠j) : f i^2≠f j^2 := by
  intro h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with a|a
  · exact ne (li.injective a)
  · exact ne (li.eq_of_smul_apply_eq_smul_apply (1:ℤ) (-1:ℤ) i j one_ne_zero (by simpa using a))

private noncomputable def shape (k : ℤ) :=
  let B := nums k
  B 0*B 1*B 2*(B 0^2-B 1^2)*(B 0^2-B 2^2)*(B 1^2-B 2^2)

private theorem shape_nz (k : ℤ) (hk : k≠0) : shape k≠0 := by
  let I := independent_nums k hk
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (I.ne_zero 0) (I.ne_zero 1))
    (I.ne_zero 2)) (sub_ne_zero.mpr (sq_different I (by decide : (0:Fin 3)≠1))))
    (sub_ne_zero.mpr (sq_different I (by decide : (0:Fin 3)≠2))))
    (sub_ne_zero.mpr (sq_different I (by decide : (1:Fin 3)≠2)))

private theorem rho_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (o : Bool)
    (P : Point R) : f ∘ rho o P=rho o (f ∘ P) := by
  cases o <;> funext i <;> fin_cases i <;> rfl

private theorem pair_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 3)
    (P : Point R) : f (pair i P)=pair i (f ∘ P) := by
  fin_cases i <;> simp [pair,Function.comp_def]

private def idx (o : Bool) : Fin 3 → Fin 3 := if o then ![2,0,1] else ![0,2,1]
private theorem inj_idx (o : Bool) : Function.Injective (idx o) := by cases o <;> decide
private theorem index {R : Type*} (o : Bool) (P : Point R) (j : Fin 3) :
    rho o P j.castSucc=P (idx o j).castSucc := by cases o <;> fin_cases j <;> rfl

set_option maxHeartbeats 700000 in
theorem choose_avoidance (d k a h : ℤ) (i : Fin 3) (o : Bool) (hk : k≠0) (hh : h≠0) :
    ∃ Q : ℤ[X], Q≠0 ∧ ∀ s : ℤ, Q.eval s≠0 →
      let B := rho o (curve d k s 1)
      (∀ j : Fin 3, B j.castSucc≠0) ∧
      (∀ j l : Fin 3, j≠l → B j.castSucc^2≠B l.castSucc^2) ∧
      -(a^2)*pair i B*B 3≠s^18*h := by
  let V := rho o (curve (C d) (C k) (X:ℤ[X]) 1)
  let W := C (-(a^2))*pair i V*V 3
  have deg : W.natDegree≤17 := by
    cases o <;> fin_cases i <;> simp [W,V,pair,rho,curve] <;> compute_degree!
  have diff : W-X^18*C h≠0 := by
    intro z
    have e := congrArg (fun f : ℤ[X] => f.coeff 18) (sub_eq_zero.1 z)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree<18)] at e
    simpa [coeff_mul_C,coeff_X_pow] using (show False from hh (by simpa [coeff_mul_C,coeff_X_pow] using e.symm))
  refine ⟨shape k*(W-X^18*C h),mul_ne_zero (shape_nz k hk) diff,?_⟩
  intro s hn
  let B := curve d k s 1
  have val (j : Fin 3) : (nums k j).eval s=B j.castSucc := by
    rw [← nums_eq d]
    have z := congrFun (map_curve (evalRingHom s) (C d) (C k) X 1) j.castSucc
    simpa [Function.comp_def,B] using z
  have hsh : (shape k).eval s≠0 := (mul_ne_zero_iff.1 (by simpa only [eval_mul] using hn)).1
  simp only [shape,eval_mul,eval_sub,eval_pow,val,mul_ne_zero_iff,sub_ne_zero] at hsh
  have sx (j : Fin 3) : B j.castSucc≠0 := by fin_cases j <;> tauto
  have sn (j l : Fin 3) (hjl : j≠l) : B j.castSucc^2≠B l.castSucc^2 := by
    fin_cases j <;> fin_cases l <;> first | contradiction | tauto | exact Ne.symm (by tauto)
  intro BP
  have ix (j : Fin 3) : BP j.castSucc=B (idx o j).castSucc := index o B j
  refine ⟨fun j => (ix j).symm ▸ sx _,fun j l h => ?_,?_⟩
  · rw [ix,ix]
    exact sn _ _ (fun z => h (inj_idx o z))
  · have wd (j : Fin 4) : (V j).eval s=BP j := by
      have z := congrFun ((rho_map (evalRingHom s) o _).trans (congrArg (rho o)
        (map_curve (evalRingHom s) (C d) (C k) X 1))) j
      simpa [V,BP,Function.comp_def] using z
    have ew : W.eval s= -(a^2)*pair i BP*BP 3 := by
      simp only [W,eval_mul,eval_C,wd]
      suffices z : (pair i V).eval s=pair i BP by rw [z]
      fin_cases i <;> simp [pair,wd]
    have hdr := (mul_ne_zero_iff.1 (by simpa only [eval_mul] using hn)).2
    simpa [ew,sub_ne_zero] using hdr

#print axioms choose_avoidance
end ThreeCubesResearch.UniformRichmond
