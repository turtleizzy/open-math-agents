import CubicGapExceptionalTangentChart

/-! Every tangent direction, including one with nonzero denominator
coordinate, projects to the same explicit integral diagonal-node chart. -/
namespace ThreeCubesResearch.CubicGapExceptionalTangentProjection
open CubicPath TangentPencil CubicGapExceptionalTangentChart

theorem translate {K : Type*} [CommRing K] (n a b : K) (P W : Point K)
    (hp : On n P) (tan : mix n P W=0) :
    third n P (lin a b W P)=scale (a^3) (third n P W) := by
  have zero : surface n P=0 := sub_eq_zero.mpr hp
  have f : surface n (lin a b W P)=a^3*surface n W+3*a^2*b*mix n W P := by
    dsimp [surface,lin,mix,On] at hp tan ⊢; linear_combination b^3*hp+3*a*b^2*tan
  have m : mix n (lin a b W P) P=a^2*mix n W P := by
    dsimp [mix,lin,On] at hp tan ⊢; linear_combination b^2*hp+2*a*b*tan
  funext i
  dsimp only [third,scale]
  rw [f,m]; dsimp only [lin]; ring

theorem spans {K : Type*} [Field K] (n x y z e : K) (W : Point K) (zn : z≠0) (qn : q₁ x z≠0)
    (zero : W 3=0) (tan : mix n (O x y z e) W=0) :
    ∃ s t : K, W=lin s t (U x z) (J x y z) := by
  let t := W 1/(q₁ x z*z^2)
  let s := W 0/z^2+cross x y z*t
  let D := lin s t (U x z) (J x y z)
  have s₀ : D 0=W 0 := by dsimp [D,s,t,lin,U,J,V]; field_simp <;> ring
  have s₁ : D 1=W 1 := by dsimp [D,s,t,lin,U,J,V]; field_simp <;> ring
  have s₃ : D 3=W 3 := by simp [D,lin,U,J,V,zero]
  have td := tangent n x y z e s t
  change mix n (O x y z e) D=0 at td
  have f : z^2*(D 2-W 2)=0 := by
    dsimp [mix,O] at td tan; rw [s₀,s₁,s₃] at td; linear_combination td-tan
  have s₂ := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (pow_ne_zero _ zn))
  refine ⟨s,t,?_⟩
  funext i
  fin_cases i <;> first | exact s₀.symm | exact s₁.symm | exact s₂.symm | exact s₃.symm

theorem all_directions {K : Type*} [Field K] (n x y z e : K) (W : Point K)
    (hp : x^3+y^3+z^3=n*e^3) (zn : z≠0) (qn : q₁ x z≠0) (tan : mix n (O x y z e) W=0) :
    ∃ s t : K, chart n x y z e s t=scale (e^3) (third n (O x y z e) W) := by
  let T := lin e (-(W 3)) W (O x y z e)
  have z0 : T 3=0 := by dsimp [T,lin,O]; ring
  have pp : On n (O x y z e) := hp
  have pt : mix n (O x y z e) (O x y z e)=0 := by
    dsimp [On,mix,O] at pp ⊢; linear_combination pp
  have mt : mix n (O x y z e) T=0 := by
    rw [show T=lin e (-(W 3)) W (O x y z e) from rfl,mix_lin,tan,pt]; ring
  obtain ⟨s,t,st⟩ := spans n x y z e T zn qn z0 mt
  refine ⟨s,t,?_⟩
  rw [represents,←st]
  exact translate n e (-(W 3)) (O x y z e) W pp tan

#print axioms all_directions
end ThreeCubesResearch.CubicGapExceptionalTangentProjection
