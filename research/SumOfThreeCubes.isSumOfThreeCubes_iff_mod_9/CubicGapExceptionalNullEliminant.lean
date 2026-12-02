import CubicGapExceptionalCubicCriteria

/-! Uniform exceptional shift polynomial for the cubic tested at the
null directions of the polar conic. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalNullEliminant
open CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry CubicGapExceptionalCubicCriteria Polynomial

def aux {K : Type*} [CommRing K] (a b c d k x y : K) := polar a b c d (k*y) x x y

theorem coefficients {K : Type*} [CommRing K] (a b c d k x y : K) :
    aux a b c d k x y=cubic b (3*a*k+2*c) (2*b*k+3*d) (c*k) x y := by
  dsimp [aux,polar,cubic]; ring

theorem aux_ne {a b c d k : ℤ} (an : a≠0) (kn : k≠0) :
    aux (a:ℚ[X]) b c d k 1 X≠0 := by
  have z : aux (a:ℚ[X]) b c d k 1 X=
        C (b:ℚ)+C (3*(a:ℚ)*k+2*c)*X+C (2*(b:ℚ)*k+3*d)*X^2+C ((c:ℚ)*k)*X^3 := by
    rw [coefficients]; dsimp [cubic]; simp [map_add,map_mul,map_ofNat] <;> ring
  intro zero
  have z₁ := congrArg (fun p : ℚ[X] => p.coeff 1) (zero.symm.trans z)
  have z₃ := congrArg (fun p : ℚ[X] => p.coeff 3) (zero.symm.trans z)
  simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,coeff_zero] at z₁ z₃
  norm_num at z₁ z₃
  have az : (a:ℚ)≠0 := by exact_mod_cast an
  have kz : (k:ℚ)≠0 := by exact_mod_cast kn
  rcases z₃ with cc|kk
  · simp [cc,az,kz] at z₁
  · exact kn kk

theorem algebraic {K : Type} [Field K] [CharZero K] (a b c d k : ℤ) (an : a≠0) (kn : k≠0)
    (irr : Irreducible (P a b c d)) (s z : K) (defect : aux (a:K) b c d k 1 z=0)
    (null : polar (a:K) b c d s 1 1 z=0) : IsAlgebraic ℤ s := by
  let L := algebraicClosure ℚ K
  have zm : z∈L := by
    apply mem_algebraicClosure_iff.mpr
    exact ⟨aux (a:ℚ[X]) b c d k 1 X,aux_ne an kn,by simpa [aux,polar,map_ofNat] using defect⟩
  have eqn : dx (a:K) b c 1 z*s+dy (b:K) c d 1 z=0 := by
    dsimp [dx,dy,polar] at null ⊢; linear_combination null
  have dn : dx (a:K) b c 1 z≠0 := by
    intro b₁
    have b₂ : dy (b:K) c d 1 z=0 := by simpa [b₁] using eqn
    have ff : 3*cubic (a:K) b c d 1 z=0 := by
      dsimp [dx,dy,cubic] at b₁ b₂ ⊢; linear_combination b₁+z*b₂
    have sm := simple an irr (1:K) z (Or.inl one_ne_zero) ((mul_eq_zero.mp ff).resolve_left (by norm_num))
    tauto
  let Z : L := ⟨z,zm⟩
  let elt : L := -dy (b:L) c d 1 Z/dx (a:L) b c 1 Z
  have eqs : s=(elt:K) := by
    have embed : (elt:K)= -dy (b:K) c d 1 z/dx (a:K) b c 1 z := by
      dsimp [elt,dy,dx,Z]
      norm_cast
    rw [embed]
    apply (eq_div_iff dn).mpr
    linear_combination eqn
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (mem_algebraicClosure_iff.mp (eqs ▸ elt.property))

theorem uniform (a b c d k : ℤ) (an : a≠0) (kn : k≠0) (irr : Irreducible (P a b c d)) :
    ∃ H : ℤ[X], H≠0 ∧ ∀ (K : Type) [Field K] (s z : K),
      aux (a:K) b c d k 1 z=0 → polar (a:K) b c d s 1 1 z=0 → H.eval₂ (Int.castRingHom K) s=0 := by
  let A := MvPolynomial (Fin 2) ℤ
  let S : A := MvPolynomial.X 0
  let Z : A := MvPolynomial.X 1
  obtain ⟨H,hn,bound⟩ := CubicGapProjectiveParameters.patch (aux (a:A) b c d k 1 Z)
    (polar (a:A) b c d S 1 1 Z) 0 1 S (by
      intro K _ _ f zero null _ _
      apply algebraic a b c d k an kn irr (f S) (f Z)
      · simpa [aux,polar,map_ofNat] using zero
      · simpa [polar,map_ofNat] using null)
  refine ⟨H,hn,?_⟩
  intro K _ s z zero null
  let f := MvPolynomial.eval₂Hom (Int.castRingHom K) ![s,z]
  have fs : f S=s := by simp [f,S]
  have fz : f Z=z := by simp [f,Z]
  rw [←fs]
  apply bound K f
  · simpa [aux,polar,map_ofNat,fs,fz] using zero
  · simpa [polar,map_ofNat,fs,fz] using null
  · simp
  · simp

#print axioms uniform
end ThreeCubesResearch.CubicGapExceptionalNullEliminant
