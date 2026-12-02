import CubicGapExceptionalOldUnits
import CubicGapExceptionalHensel

/-! From a primitive residue point to simultaneous p-adic input units on a
smooth exceptional conic, including when the given point is at infinity. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalAffineLifts
open CubicGapExceptionalParametrization CubicGapExceptionalContraction Polynomial

theorem affine_of_projective {K : Type*} [Field K] {A B D C₀ : K}
    (det : A*D-B^2≠0) (two : (2:K)≠0)
    {Z : Fin 3→K} (on : conic A B D C₀ Z=0) (prim : ∃ i, Z i≠0) :
    ∃ x y : K, A*x^2+2*B*x*y+D*y^2=C₀ := by
  have toA (P : Fin 3→K) (h : conic A B D C₀ P=0) (r : P 2≠0) := by
    refine (show ∃ x y : K, A*x^2+2*B*x*y+D*y^2=C₀ from ⟨P 0/P 2,P 1/P 2,?_⟩)
    field_simp; unfold conic at h; linear_combination h
  by_cases nz : Z 2≠0
  · exact toA Z on nz
  have zz := not_not.mp nz
  let u := A*Z 0+B*Z 1
  let v := B*Z 0+D*Z 1
  have alive : u≠0 ∨ v≠0 := by
    by_contra! bad
    have h₀ : (A*D-B^2)*Z 0=0 := by dsimp [u,v] at bad; linear_combination D*bad.1-B*bad.2
    have h₁ : (A*D-B^2)*Z 1=0 := by dsimp [u,v] at bad; linear_combination A*bad.2-B*bad.1
    obtain ⟨i,hi⟩ := prim
    fin_cases i <;> first | exact hi ((mul_eq_zero.mp h₀).resolve_left det) | exact hi ((mul_eq_zero.mp h₁).resolve_left det) | exact hi zz
  rcases alive with h|h
  · let T : Fin 3→K := ![1,0,1]
    apply toA _ (project_mem on T)
    simpa [project,bil,T,zz,u,add_comm,two] using h
  · let T : Fin 3→K := ![0,1,1]
    apply toA _ (project_mem on T)
    simpa [project,bil,T,zz,v,add_comm,two] using h

private theorem rootLift {p : ℕ} [Fact p.Prime] (A B C : ℤ) (x : ZMod p)
    (root : (A:ZMod p)*x^2+B*x+C=0) (unit : 2*(A:ZMod p)*x+B≠0) :
    ∃ u : ℤ_[p], (A:ℤ_[p])*u^2+B*u+C=0 ∧ PadicInt.toZMod u=x := by
  let F : ℤ[X] := Polynomial.C A*X^2+Polynomial.C B*X+Polynomial.C C
  let a : ℤ := x.val
  have ar : (a:ZMod p)=x := by simp [a]
  have h₁ : ((F.eval a:ℤ):ZMod p)=0 := by simpa [F,ar] using root
  have h₂ : ((F.derivative.eval a:ℤ):ZMod p)≠0 := by
    simp [F,ar,derivative_add,derivative_C_mul,derivative_X_pow]
    convert unit using 2 <;> ring
  obtain ⟨u,hu,ur⟩ := PairSumFibers.hensel_simple F a h₁ h₂
  exact ⟨u,by simpa [F,map_ofNat] using hu,ur.trans ar⟩

theorem conicLift {p : ℕ} [Fact p.Prime] (A B D c : ℤ) (x y : ZMod p)
    (two : (2:ZMod p)≠0) (unit : (c:ZMod p)≠0)
    (root : (A:ZMod p)*x^2+2*B*x*y+D*y^2=c) :
    ∃ u v : ℤ_[p], (A:ℤ_[p])*u^2+2*B*u*v+D*v^2=c ∧
      PadicInt.toZMod u=x ∧ PadicInt.toZMod v=y := by
  have solve (A B D : ℤ) (x y : ZMod p) (h : (A:ZMod p)*x^2+2*B*x*y+D*y^2=c)
      (d : (A:ZMod p)*x+B*y≠0) : ∃ u v : ℤ_[p], (A:ℤ_[p])*u^2+2*B*u*v+D*v^2=c ∧
        PadicInt.toZMod u=x ∧ PadicInt.toZMod v=y := by
    let b : ℤ := y.val
    have br : (b:ZMod p)=y := by simp [b]
    obtain ⟨u,e,ur⟩ := rootLift A (2*B*b) (D*b^2-c) x
      (by push_cast; rw [br]; linear_combination h)
      (by push_cast; rw [br]; convert mul_ne_zero two d using 2 <;> ring)
    refine ⟨u,b,?_,ur,?_⟩
    · push_cast at e; linear_combination e
    · simpa using br
  by_cases d : (A:ZMod p)*x+B*y≠0
  · exact solve A B D x y root d
  · have d' : (D:ZMod p)*y+B*x≠0 := by
      intro zero
      apply unit
      have q := not_not.mp d
      linear_combination -root+x*q+y*zero
    obtain ⟨v,u,e,vr,ur⟩ := solve D B A y x (by linear_combination root) d'
    exact ⟨u,v,by linear_combination e,ur,vr⟩

/-- Both p-adic inputs can be made units simultaneously from any primitive
residue point on a smooth exceptional conic. -/
theorem smooth_units {p : ℕ} [Fact p.Prime] (a b c d A B D C₀ s t : ℤ)
    (ha : (a:ZMod p)≠0) (nonsingular : (A:ZMod p)*D-B^2≠0) (cn : (C₀:ZMod p)≠0)
    (two : (2:ZMod p)≠0) (big : 18<p)
    {Z : Fin 3→ZMod p} (on : conic (A:ZMod p) B D C₀ Z=0) (prim : ∃ i, Z i≠0) :
    ∃ u v : ℤ_[p], (A:ℤ_[p])*u^2+2*B*u*v+D*v^2=C₀ ∧
      cubic (a:ZMod p) b c d (PadicInt.toZMod u+s) (PadicInt.toZMod v+t)≠0 ∧
      cubic (a:ZMod p) b c d (PadicInt.toZMod u-s) (PadicInt.toZMod v-t)≠0 := by
  obtain ⟨x,y,h⟩ := affine_of_projective nonsingular two on prim
  obtain ⟨P,e,r,plus,minus⟩ := CubicGapExceptionalOldUnits.smooth (b:=(b:ZMod p)) (c:=c) (d:=d)
    s t ha nonsingular cn two (by simpa using big) h
  let X := P 0/P 2
  let Y := P 1/P 2
  have eqn : (A:ZMod p)*X^2+2*B*X*Y+D*Y^2=C₀ := by
    dsimp [X,Y]; field_simp; dsimp [conic] at e; linear_combination e
  obtain ⟨u,v,pd,uu,vv⟩ := conicLift A B D C₀ X Y two cn eqn
  refine ⟨u,v,pd,?_,?_⟩ <;> rw [uu,vv] <;> intro z
  · apply plus; dsimp [X,Y,cubic] at z ⊢; field_simp at z; linear_combination z
  · apply minus; dsimp [X,Y,cubic] at z ⊢; field_simp at z; linear_combination z

#print axioms affine_of_projective
#print axioms conicLift
#print axioms smooth_units
end ThreeCubesResearch.CubicGapExceptionalAffineLifts
