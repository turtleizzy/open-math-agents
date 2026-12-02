import DegreeFiveCenteredDegrees
import DegreeFiveCenteredCoefficients
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

namespace ThreeCubesResearch.DegreeFiveCenteredNormalization
open Polynomial DegreeFiveCenteredEquations DegreeFiveCenteredCoefficients DegreeFiveCenteredDegrees

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem chart {a u v w z e0 e1 e2 e3 e4 : ℚ}
    (he : AffineIdentity a u v w z e0 e1 e2 e3 e4 (1/108)) :
    ∃ a v w z : ℚ, ZeroChart a v w z ∨ NonzeroChart a v w z := by
  by_cases hu : u=0
  · subst u
    exact ⟨a,v,w,z,Or.inl (zero_of_affine a v w z e0 e1 e2 e3 e4 he)⟩
  · let h : ℚ := 1/(108*u^6)
    have hn : h≠0 := div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))
    apply Exists.intro (a/u^2)
    apply Exists.intro (v/u^2)
    apply Exists.intro (w/u^3)
    apply Exists.intro (z/u^4)
    apply Or.inr
    apply nonzero_of_affine _ _ _ _ (e0/u^5) (e1/u^4) (e2/u^3) (e3/u^2) (e4/u) h hn
    obtain ⟨m,n,he⟩ := he
    refine ⟨m/u^11,n/u^12,?_⟩
    intro t
    have eqZ :
        (t^4+1*t^3+v/u^2*t^2+w/u^3*t+z/u^4)*u^4 =
        (u*t)^4+u*(u*t)^3+v*(u*t)^2+w*(u*t)+z := by field_simp [hu]
    have eqH : (t^2+a/u^2)*u^2=(u*t)^2+a := by field_simp [hu]
    have eqD : (t^5+(e4/u)*t^4+e3/u^2*t^3+e2/u^3*t^2+e1/u^4*t+e0/u^5)*u^5 =
        (u*t)^5+e4*(u*t)^4+e3*(u*t)^3+e2*(u*t)^2+e1*(u*t)+e0 := by field_simp [hu]
    have e := he (u*t)
    rw [←eqZ,←eqH,←eqD] at e
    generalize t^4+1*t^3+v/u^2*t^2+w/u^3*t+z/u^4 = zz at e ⊢
    generalize t^2+a/u^2 = hh at e ⊢
    generalize t^5+e4/u*t^4+e3/u^2*t^3+e2/u^3*t^2+e1/u^4*t+e0/u^5 = dd at e ⊢
    dsimp only [h]
    linear_combination (norm := (field_simp [hu] ; ring)) e/u^12

theorem of_shape {H D Z : ℚ[X]} {m n : ℚ} (hs : Shape H D Z m n) :
    ∃ a v w z : ℚ, ZeroChart a v w z ∨ NonzeroChart a v w z := by
  obtain ⟨hd,dd,zd,lead,eqn⟩ := hs
  let A := D.leadingCoeff
  let B := Z.leadingCoeff
  let J := H.leadingCoeff
  have hA : A≠0 := leadingCoeff_ne_zero.mpr (by rintro e; simp [e] at dd)
  have hB : B≠0 := leadingCoeff_ne_zero.mpr (by rintro e; simp [e] at zd)
  have hJ : J≠0 := leadingCoeff_ne_zero.mpr (by rintro e; simp [e] at hd)
  change J*A^2=B^3 at lead
  let u := B/A
  let k := A*u^5
  let r := -H.coeff 1/(2*J)
  have hu : u≠0 := div_ne_zero hB hA
  have hk : k≠0 := mul_ne_zero hA (pow_ne_zero _ hu)
  have hkZ : B*u^4=k := by dsimp [k,u]; field_simp [hA]
  have hkH : J*u^2=k := by
    dsimp only [k,u]
    linear_combination (norm := (field_simp [hA] ; ring)) (B^2/A^4)*lead
  have hcent : 2*J*r+H.coeff 1=0 := by dsimp only [r]; field_simp [hJ] ; ring
  let L : ℚ[X] := C u*X+C r
  have dx : (C u*X).natDegree=1 := by rw [natDegree_C_mul_of_isUnit hu.isUnit,natDegree_X]
  have dlt : (C r).natDegree < (C u*X).natDegree := by rw [natDegree_C,dx]; decide
  have ld : L.natDegree=1 := (natDegree_add_eq_left_of_natDegree_lt dlt).trans dx
  have ll : L.leadingCoeff=u := (leadingCoeff_add_of_degree_lt' (degree_lt_degree dlt)).trans (leadingCoeff_C_mul_X u)
  let scaled (p : ℚ[X]) := C k⁻¹*p.comp L
  have scaled_degree (p : ℚ[X]) : (scaled p).natDegree=p.natDegree := by
    dsimp only [scaled]
    rw [natDegree_C_mul_of_isUnit (inv_ne_zero hk).isUnit,natDegree_comp,ld,mul_one]
  have scaled_lc (p : ℚ[X]) : (scaled p).leadingCoeff=k⁻¹*(p.leadingCoeff*u^p.natDegree) := by
    dsimp only [scaled]
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by omega : L.natDegree≠0),ll]
  have zmon : (scaled Z).coeff 4=1 := by
    have e := (scaled_degree Z).trans zd
    rw [←e,coeff_natDegree,scaled_lc,zd,show Z.leadingCoeff=B from rfl,hkZ,inv_mul_cancel₀ hk]
  have dmon : (scaled D).coeff 5=1 := by
    have e := (scaled_degree D).trans dd
    rw [←e,coeff_natDegree,scaled_lc,dd,show D.leadingCoeff*u^5=k from rfl,inv_mul_cancel₀ hk]
  have scaled_eval (p : ℚ[X]) (t : ℚ) : p.eval (u*t+r) = k*(scaled p).eval t := by
    dsimp only [scaled,L]
    simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X]
    field_simp [hk]
  have hcoeff : H.coeff 2=J := by rw [←hd,coeff_natDegree]
  have hform (s : ℚ) : H.eval s = H.coeff 0+H.coeff 1*s+J*s^2 := by
    have e := congrArg (eval s) (H.as_sum_range_C_mul_X_pow' (n:=3) (by omega))
    simpa [Finset.sum_range_succ,hcoeff] using e
  let a := H.eval r/k
  have formH (t : ℚ) : H.eval (u*t+r) = k*(t^2+a) := by
    dsimp only [a]
    have ec : k*(H.eval r/k)=H.eval r := by field_simp [hk]
    rw [mul_add,ec,hform,hform]
    linear_combination t^2*hkH+u*t*hcent
  let z := scaled Z
  let d := scaled D
  have formZ (t : ℚ) : z.eval t = t^4+z.coeff 3*t^3+z.coeff 2*t^2+z.coeff 1*t+z.coeff 0 := by
    have e := congrArg (eval t) (z.as_sum_range_C_mul_X_pow' (n:=5) (by change (scaled Z).natDegree<5; rw [scaled_degree,zd]; decide))
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,eval_add,eval_mul,eval_C,eval_pow,eval_X] at e
    change z.coeff 4=1 at zmon
    rw [zmon] at e
    linear_combination e
  have formD (t : ℚ) : d.eval t = t^5+d.coeff 4*t^4+d.coeff 3*t^3+d.coeff 2*t^2+d.coeff 1*t+d.coeff 0 := by
    have e := congrArg (eval t) (d.as_sum_range_C_mul_X_pow' (n:=6) (by change (scaled D).natDegree<6; rw [scaled_degree,dd]; decide))
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,eval_add,eval_mul,eval_C,eval_pow,eval_X] at e
    change d.coeff 5=1 at dmon
    rw [dmon] at e
    linear_combination e
  apply chart (a:=a) (u:=z.coeff 3) (v:=z.coeff 2) (w:=z.coeff 1) (z:=z.coeff 0)
    (e0:=d.coeff 0) (e1:=d.coeff 1) (e2:=d.coeff 2) (e3:=d.coeff 3) (e4:=d.coeff 4)
  refine ⟨m*u/k^3,(m*r+n)/k^3,?_⟩
  intro t
  rw [←formZ,←formD]
  have e := congrArg (eval (u*t+r)) eqn
  simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_add,eval_X] at e
  rw [scaled_eval Z,scaled_eval D,formH] at e
  change (k*z.eval t)^3-k*(t^2+a)*(k*d.eval t)^2-(1/108)*(k*(t^2+a))^3=m*(u*t+r)+n at e
  linear_combination (norm := (field_simp [hk] ; ring)) e/k^3

theorem of_bounded_section {x y z : ℚ[X]} {m n : ℚ} (hm : m≠0)
    (dx : x.natDegree≤5) (dy : y.natDegree≤5) (dz : z.natDegree≤5)
    (eqn : x^3+y^3+z^3=C m*X+C n) :
    ∃ a v w z : ℚ, ZeroChart a v w z ∨ NonzeroChart a v w z := by
  obtain ⟨H,D,Z,hs⟩ := DegreeFiveCenteredDegrees.of_bounded_section hm dx dy dz eqn
  exact of_shape hs

#print axioms of_bounded_section
end ThreeCubesResearch.DegreeFiveCenteredNormalization
