import CubicGapExceptionalLocalGeometry

/-! Finding simultaneous old units in the finite residue field at a smooth
or singular exceptional conic, and in the scaled kernel branch. -/
noncomputable section
set_option maxHeartbeats 900000
namespace ThreeCubesResearch.CubicGapExceptionalOldUnits
open Polynomial CubicGapExceptionalContraction CubicGapExceptionalParametrization
open CubicGapExceptionalFiniteLines

variable {K : Type*} [Field K] [Fintype K]

private theorem parameter {P : K[X]} (nz : P≠0) (bd : P.natDegree<Fintype.card K) :
    ∃ t : K, P.eval t≠0 := by
  by_contra! bad
  exact nz (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id bad bd)

/-- A smooth conic with a known affine point has a finite point where both
translated binary cubic values are nonzero. -/
theorem smooth {a b c d A B D C₀ x y : K} (s t : K) (ha : a≠0)
    (det : A*D-B^2≠0) (cn : C₀≠0) (two : (2:K)≠0)
    (big : 18<Fintype.card K) (point : A*x^2+2*B*x*y+D*y^2=C₀) :
    ∃ Z : Fin 3→K, conic A B D C₀ Z=0 ∧ Z 2≠0 ∧
      cubic a b c d (Z 0+Z 2*s) (Z 1+Z 2*t)≠0 ∧ cubic a b c d (Z 0-Z 2*s) (Z 1-Z 2*t)≠0 := by
  classical
  let f : K[X] := C a*X^3+C b*X^2+C c*X+C d
  have fd : f.natDegree=3 := by dsimp [f]; compute_degree!
  have fn : f≠0 := fun e => by simp [e] at fd
  let T := f.roots.toFinset
  have card : T.card≤3 := (Multiset.toFinset_card_le _).trans ((card_roots' f).trans_eq fd)
  let I := Bool × Option {z // z∈T}
  let e : Bool→K := fun b => if b then 1 else -1
  let l (i : I) : K := match i.2 with | none => 0 | some _ => 1
  let m (i : I) : K := match i.2 with | none => 1 | some z => -z.val
  let g (i : I) : K := e i.1*(l i*s+m i*t)
  have non (i : I) : l i≠0 ∨ m i≠0 ∨ g i≠0 := by
    rcases i with ⟨b,i⟩; cases i <;> simp [l,m]
  have hb : 2*(Fintype.card I+1)<Fintype.card K := by
    simpa [I,Fintype.card_prod,Fintype.card_option] using (show 2*(2*(T.card+1)+1)<Fintype.card K by omega)
  obtain ⟨Z,on,zn,lines⟩ := avoid l m g non hb det cn two point
  have clean (j : Bool) : cubic a b c d (Z 0+e j*Z 2*s) (Z 1+e j*Z 2*t)≠0 := by
    let h := Z 0+e j*Z 2*s
    let k := Z 1+e j*Z 2*t
    have k0 : k≠0 := by
      have z := lines (j,none)
      change 0*Z 0+1*Z 1+e j*(0*s+1*t)*Z 2≠0 at z
      intro ze
      apply z
      dsimp [k] at ze
      linear_combination ze
    intro pole
    have root : f.eval (h/k)=0 := by
      dsimp [f]; simp only [eval_add,eval_C,eval_mul,eval_X,eval_pow]
      field_simp; change cubic a b c d h k=0 at pole
      dsimp [cubic] at pole; linear_combination pole
    let z : {z // z∈T} := ⟨h/k,Multiset.mem_toFinset.mpr ((mem_roots fn).mpr root)⟩
    have no := lines (j,some z)
    apply no
    change 1*Z 0+(-(h/k))*Z 1+(e j*(1*s+(-(h/k))*t))*Z 2=0
    have eq : h/k*k=h := div_mul_cancel₀ h k0
    change h/k*(Z 1+e j*Z 2*t)=Z 0+e j*Z 2*s at eq
    linear_combination -eq
  exact ⟨Z,on,zn,by simpa [e] using clean true,by simpa [e,sub_eq_add_neg] using clean false⟩

private def along (a b c d x y s t : K) := cubic (C a) (C b) (C c) (C d)
  (C x + X*C s) (C y+X*C t)

private theorem along_eval (a b c d x y s t r : K) :
    (along a b c d x y s t).eval r=cubic a b c d (x+r*s) (y+r*t) := by
  simp [along,cubic]; ring

private theorem along_degree (a b c d x y s t : K) : (along a b c d x y s t).natDegree≤3 := by
  unfold along cubic; compute_degree

private theorem along_nonzero {a b c d s t : K} (h : cubic a b c d s t≠0) (x y : K) :
    along a b c d x y s t≠0 := by
  intro z
  have eqn : along a b c d x y s t =
      C (cubic a b c d s t)*X^3+C (polar a b c d x y s t)*X^2+
      C (polar a b c d s t x y)*X+C (cubic a b c d x y) := by
    unfold along cubic polar; simp only [map_add,map_mul,map_pow,map_ofNat]; ring
  rw [z] at eqn
  have e := congrArg (fun p : K[X] => p.coeff 3) eqn
  simp only [coeff_zero,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at e
  norm_num at e; exact h e.symm

/-- Translating along a null direction incapable of being a pole gives an
entire affine line of candidates even if the conic is singular. -/
theorem singular {a b c d A B D C₀ x y j l : K} (s t : K)
    (rootfree : cubic a b c d j l≠0) (big : 6<Fintype.card K)
    (p : A*x^2+2*B*x*y+D*y^2=C₀) (nul₁ : A*j+B*l=0) (nul₂ : B*j+D*l=0) :
    ∃ xx yy : K, A*xx^2+2*B*xx*yy+D*yy^2=C₀ ∧
      cubic a b c d (xx+s) (yy+t)≠0 ∧ cubic a b c d (xx-s) (yy-t)≠0 := by
  let P := along a b c d (x+s) (y+t) j l
  let Q := along a b c d (x-s) (y-t) j l
  have non : P*Q≠0 := mul_ne_zero (along_nonzero rootfree (x+s) (y+t)) (along_nonzero rootfree (x-s) (y-t))
  have bd := (natDegree_mul_le (p:=P) (q:=Q)).trans (Nat.add_le_add (along_degree ..) (along_degree ..))
  obtain ⟨z,hz⟩ := parameter non (bd.trans_lt big)
  simp only [eval_mul,mul_ne_zero_iff,P,Q,along_eval] at hz
  refine ⟨x+z*j,y+z*l,?_,?_,?_⟩
  · linear_combination p+(2*x*z+z^2*j)*nul₁+(2*y*z+z^2*l)*nul₂
  · simpa only [add_right_comm] using hz.1
  · simpa only [sub_eq_add_neg,add_right_comm] using hz.2

/-- The scaled full-power kernel seed can avoid both old poles at once.
The multiplier stays nonzero in the residue field. -/
theorem kernel_scalar {a b c d s t : K} (x y : K) (h : cubic a b c d s t≠0)
    (big : 7<Fintype.card K) : ∃ z : K, z≠0 ∧ cubic a b c d (z*x+s) (z*y+t)≠0 ∧
      cubic a b c d (z*x-s) (z*y-t)≠0 := by
  let P := along a b c d s t x y
  let Q := along a b c d (-s) (-t) x y
  have pn : P≠0 := by intro nz; have e := along_eval a b c d s t x y 0; change P.eval _=_ at e; simp [nz] at e; exact h e.symm
  have qn : Q≠0 := by
    intro nz; have e := along_eval a b c d (-s) (-t) x y 0; change Q.eval _=_ at e
    simp [nz,cubic] at e; apply h; dsimp [cubic]; linear_combination e
  have bd := (natDegree_mul_le (p:=(X:K[X])) (q:=P*Q)).trans (Nat.add_le_add_left
    ((natDegree_mul_le (p:=P) (q:=Q)).trans (Nat.add_le_add (along_degree ..) (along_degree ..))) _)
  rw [natDegree_X] at bd
  obtain ⟨z,hz⟩ := parameter (mul_ne_zero X_ne_zero (mul_ne_zero pn qn)) (bd.trans_lt big)
  refine ⟨z,?_⟩
  simpa only [eval_mul,eval_X,mul_ne_zero_iff,P,Q,along_eval,sub_eq_add_neg,add_comm] using hz

#print axioms smooth
#print axioms singular
#print axioms kernel_scalar
end ThreeCubesResearch.CubicGapExceptionalOldUnits
