import CubicGapExceptionalNonsquareDirection

/-! Nonsquare affine Hessian values away from an arbitrary polynomial,
including Hessians with a zero leading coefficient. -/
namespace ThreeCubesResearch.CubicGapExceptionalHessianDirection
open CubicGapExceptionalNonsquareDirection Polynomial
variable {K : Type*} [Field K]

theorem factors (A B C s : K) (two : (2:K)≠0) (sn : s≠0) (disc : B^2-4*A*C=s^2) :
    ∃ a b c d μ : K, a*d-b*c≠0 ∧ μ≠0 ∧ ∀ x y : K,
      A*x^2+B*x*y+C*y^2=μ*(a*x+b*y)*(c*x+d*y) := by
  by_cases an : A=0
  · subst A
    have bn : B≠0 := by rintro rfl; exact (pow_ne_zero 2 sn) (by simpa using disc.symm)
    exact ⟨0,1,B,C,1,by simpa using bn,one_ne_zero,by intros; ring⟩
  · refine ⟨2*A,B+s,2*A,B-s,(4*A)⁻¹,?_,?_,?_⟩
    · have nn : -(2*2*A*s)≠0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two two) an) sn)
      convert nn using 1 <;> ring
    · apply inv_ne_zero; exact mul_ne_zero (by convert mul_ne_zero two two using 1 <;> norm_num) an
    · intro x y
      have four : (4:K)≠0 := by convert mul_ne_zero two two using 1 <;> norm_num
      field_simp
      linear_combination -y^2*disc

theorem avoiding_polynomial [Fintype K] (A B C s : K) (P : K[X]) (pn : P≠0)
    (two : (2:K)≠0) (odd : ringChar K≠2) (sn : s≠0) (disc : B^2-4*A*C=s^2)
    (big : 1+2*(P.natDegree+1)<Fintype.card K) :
    ∃ z : K, ¬IsSquare (A*z^2+B*z+C) ∧ P.eval z≠0 := by
  classical
  obtain ⟨a,b,c,d,μ,det,mun,hess⟩ := factors A B C s two sn disc
  let Z := P.roots.toFinset
  let I := Option Z
  let h : I→K := Option.elim' 0 (fun _ => 1)
  let j : I→K := Option.elim' 1 (fun z => -(z:K))
  have non (i : I) : h i≠0 ∨ j i≠0 := by cases i <;> simp [h,j,Option.elim']
  have card : Fintype.card I ≤ P.natDegree+1 := by
    have le := P.roots.toFinset_card_le.trans (Polynomial.card_roots' P)
    change Fintype.card (Option Z)≤_
    rw [Fintype.card_option,Fintype.card_coe]
    exact Nat.add_le_add_right le 1
  obtain ⟨x,y,ns,avoid⟩ := avoid a b c d μ det mun odd h j non (by omega)
  have yn : y≠0 := by simpa [h,j,Option.elim'] using avoid none
  refine ⟨x/y,?_,?_⟩
  · rintro ⟨w,eqn⟩
    apply ns
    refine ⟨y*w,?_⟩
    rw [←hess]
    field_simp at eqn
    linear_combination eqn
  · intro root
    have mem : x/y∈Z := by simpa [Z,mem_roots pn,IsRoot] using root
    have n := avoid (some ⟨x/y,mem⟩)
    dsimp [h,j,Option.elim'] at n
    apply n
    field_simp; ring

#print axioms avoiding_polynomial
end ThreeCubesResearch.CubicGapExceptionalHessianDirection
