import CubicGapExceptionalAffineLifts

/-! The singular reduction of an exceptional conic has a safe p-adic point
whenever its isotropic direction is a non-pole of the binary cubic. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalSingularLifts
open CubicGapExceptionalParametrization CubicGapExceptionalContraction

theorem singular_units {p : ℕ} [Fact p.Prime] (a b c d A B D C₀ s t : ℤ)
    (sing : (A:ZMod p)*D-B^2=0) (cn : (C₀:ZMod p)≠0)
    (two : (2:ZMod p)≠0) (big : 6<p)
    (safe : ∀ j l : ZMod p, (j≠0 ∨ l≠0) → (A:ZMod p)*j^2+2*B*j*l+D*l^2=0 →
      cubic (a:ZMod p) b c d j l≠0)
    {P : Fin 3→ℤ_[p]} (on : conic (A:ℤ_[p]) B D C₀ P=0)
    (prim : ∃ i, PadicInt.toZMod (P i)≠0) :
    ∃ Z : Fin 3→ℤ_[p], conic (A:ℤ_[p]) B D C₀ Z=0 ∧
      cubic (a:ZMod p) b c d (PadicInt.toZMod (Z 0)+PadicInt.toZMod (Z 2)*s)
        (PadicInt.toZMod (Z 1)+PadicInt.toZMod (Z 2)*t)≠0 ∧
      cubic (a:ZMod p) b c d (PadicInt.toZMod (Z 0)-PadicInt.toZMod (Z 2)*s)
        (PadicInt.toZMod (Z 1)-PadicInt.toZMod (Z 2)*t)≠0 := by
  let f := (PadicInt.toZMod : ℤ_[p]→+*ZMod p)
  let x := f (P 0)
  let y := f (P 1)
  let r := f (P 2)
  have eqn : (A:ZMod p)*x^2+2*B*x*y+D*y^2=C₀*r^2 := by
    apply sub_eq_zero.mp
    simpa only [x,y,r,conic,map_sub,map_add,map_mul,map_pow,map_zero,map_intCast,map_ofNat] using congrArg f on
  by_cases rz : r=0
  · have nz : x≠0 ∨ y≠0 := by
      by_contra! h; obtain ⟨i,hi⟩ := prim
      fin_cases i <;> first | exact hi h.1 | exact hi h.2 | exact hi rz
    have z := safe x y nz (by simpa [rz] using eqn)
    refine ⟨P,on,?_,?_⟩
    · change cubic _ _ _ _ (x+r*s) (y+r*t)≠0; simpa [rz] using z
    · change cubic _ _ _ _ (x-r*s) (y-r*t)≠0; simpa [rz] using z
  · let X := x/r
    let Y := y/r
    have hp : (A:ZMod p)*X^2+2*B*X*Y+D*Y^2=C₀ := by
      dsimp [X,Y]; field_simp; linear_combination eqn
    have null : ∃ j l : ZMod p, (j≠0 ∨ l≠0) ∧ (A:ZMod p)*j+B*l=0 ∧ (B:ZMod p)*j+D*l=0 := by
      by_cases ab : (A:ZMod p)=0 ∧ (B:ZMod p)=0
      · exact ⟨1,0,Or.inl one_ne_zero,by simp [ab.1],by simp [ab.2]⟩
      · refine ⟨-(B:ZMod p),A,?_,by ring,by linear_combination sing⟩
        by_contra! h; exact ab ⟨h.2,neg_eq_zero.mp h.1⟩
    obtain ⟨j,l,non,n₁,n₂⟩ := null
    have rootfree := safe j l non (by linear_combination j*n₁+l*n₂)
    obtain ⟨u,v,uv,plus,minus⟩ := CubicGapExceptionalOldUnits.singular (s:ZMod p) t rootfree
      (by simpa using big) hp n₁ n₂
    obtain ⟨xx,yy,e,hx,hy⟩ := CubicGapExceptionalAffineLifts.conicLift A B D C₀ u v two cn uv
    refine ⟨![xx,yy,1],?_,?_,?_⟩
    · simp [conic,e]
    · simpa [hx,hy] using plus
    · simpa [hx,hy] using minus

#print axioms singular_units
end ThreeCubesResearch.CubicGapExceptionalSingularLifts
