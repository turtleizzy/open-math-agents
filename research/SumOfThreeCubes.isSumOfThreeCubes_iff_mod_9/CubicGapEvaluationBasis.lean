import CubicGapWronskian
import CubicGapBoundaryBasis
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Turning numerator independence into a finite integral evaluation basis. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapEvaluationBasis
open Polynomial CubicGapCrossedGeometry CubicGapBoundaryBasis

private theorem find_value (P : ℚ[X]) (pn : P≠0) (s t : ℤ) (dir : s≠0 ∨ t≠0) :
    ∃ r : ℤ, s-t*r≠0 ∧ P.eval (r:ℚ)≠0 := by
  classical
  let L : ℚ[X] := C (s:ℚ)-C (t:ℚ)*X
  have ln : L≠0 := by
    intro z
    have e₀ := congrArg (eval (0:ℚ)) z
    have e₁ := congrArg (eval (1:ℚ)) z
    simp [L] at e₀ e₁
    rcases dir with d|d
    · exact d e₀
    · subst s; exact d (by simpa using e₁)
  have both := mul_ne_zero pn ln
  have inj : Function.Injective ((↑) : ℤ→ℚ) := Int.cast_injective
  obtain ⟨r,hr⟩ := ((P*L).roots.toFinset.finite_toSet.preimage inj.injOn).exists_notMem
  have neq : (P*L).eval (r:ℚ)≠0 := fun h => hr (Multiset.mem_toFinset.mpr ((mem_roots both).mpr h))
  simp only [L,eval_mul,eval_sub,eval_C,eval_X,mul_ne_zero_iff] at neq
  exact ⟨r,by exact_mod_cast neq.2,neq.1⟩

private theorem interpolate (F : Coefficients) (s t : ℤ)
    (find : ∀ a b c : ℤ, (a≠0 ∨ b≠0 ∨ c≠0) →
      ∃ r : ℤ, s-t*r≠0 ∧ a*chart F r 1 0+b*chart F r 1 1+c*chart F r 1 2≠0) :
    Nonempty (Witnesses F s t) := by
  classical
  obtain ⟨u,ur,hu⟩ := find 1 0 0 (Or.inl one_ne_zero)
  let A := chart F u 1
  have an : A 0≠0 := by simpa [A] using hu
  obtain ⟨v,vr,hv⟩ := find (-(A 1)) (A 0) 0 (Or.inr (Or.inl an))
  let B := chart F v 1
  have minor : A 0*B 1-A 1*B 0≠0 := by simpa [B,sub_eq_add_neg,add_comm] using hv
  obtain ⟨w,wr,hw⟩ := find (A 1*B 2-A 2*B 1) (A 2*B 0-A 0*B 2)
    (A 0*B 1-A 1*B 0) (Or.inr (Or.inr minor))
  let r : Fin 3→ℤ := ![u,v,w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := fun i j => chart F (r i) 1 j.castSucc
  have det : V.det≠0 := by
    intro zero
    apply hw
    rw [Matrix.det_fin_three] at zero
    dsimp [V,r,A,B] at zero ⊢
    linear_combination zero
  refine ⟨⟨r,V.adjugate,V.det,det,?_,?_⟩⟩
  · intro i; fin_cases i <;> first | exact ur | exact vr | exact wr
  · intro i j
    have eqn := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j) V.adjugate_mul
    change (V.adjugate*V) i j=(V.det • (1 : Matrix (Fin 3) (Fin 3) ℤ)) i j at eqn
    rw [Matrix.mul_apply] at eqn
    simpa [Matrix.one_apply,V] using eqn

/-- For an irreducible cubic denominator, individual numerator coprimality and
the surface identity suffice for the evaluation certificate in every direction. -/
theorem witnesses (F : Coefficients) (s t : ℤ) (dir : s≠0 ∨ t≠0) (n : ℚ)
    (irr : Irreducible (chart F (X:ℚ[X]) 1 3))
    (degree : (chart F (X:ℚ[X]) 1 3).natDegree=3)
    (cop : ∀ i : Fin 3, IsCoprime (chart F (X:ℚ[X]) 1 3) (chart F (X:ℚ[X]) 1 i.castSucc))
    (on : CubicPath.On (C n) (chart F (X:ℚ[X]) 1)) :
    Nonempty (Witnesses F s t) := by
  let W := chart F (X:ℚ[X]) 1
  have d (i : Fin 4) : (W i).natDegree≤3 := by dsimp [W,chart,TangentPencil.atBinary]; compute_degree
  apply interpolate F s t
  intro a b c non
  let P : ℚ[X] := C (a:ℚ)*W 0+C (b:ℚ)*W 1+C (c:ℚ)*W 2
  have e : W 0^3+W 1^3+W 2^3=C n*W 3^3 := on
  have pn : P≠0 := by
    intro h
    rcases non with hn|hn|hn
    · exact CubicGapWronskian.no_relation (x:=W 1) (y:=W 2) (z:=W 0) (a:=(b:ℚ)) (b:=(c:ℚ)) (c:=(a:ℚ)) irr degree (d 1) (d 2) (cop 1) (cop 2) (cop 0)
        (by linear_combination e) (by exact_mod_cast hn : (a:ℚ)≠0) (by dsimp [P] at h; linear_combination h)
    · exact CubicGapWronskian.no_relation (x:=W 2) (y:=W 0) (z:=W 1) (a:=(c:ℚ)) (b:=(a:ℚ)) (c:=(b:ℚ)) irr degree (d 2) (d 0) (cop 2) (cop 0) (cop 1)
        (by linear_combination e) (by exact_mod_cast hn : (b:ℚ)≠0) (by dsimp [P] at h; linear_combination h)
    · exact CubicGapWronskian.no_relation irr degree (d 0) (d 1) (cop 0) (cop 1) (cop 2)
        e (by exact_mod_cast hn : (c:ℚ)≠0) h
  obtain ⟨r,rr,nn⟩ := find_value P pn s t dir
  have ev (i : Fin 4) : (W i).eval (r:ℚ)=(chart F r 1 i:ℤ) := by simp [W,chart,TangentPencil.atBinary]
  simp only [P,eval_add,eval_mul,eval_C,ev] at nn
  exact ⟨r,rr,by exact_mod_cast nn⟩

#print axioms witnesses
end ThreeCubesResearch.CubicGapEvaluationBasis
