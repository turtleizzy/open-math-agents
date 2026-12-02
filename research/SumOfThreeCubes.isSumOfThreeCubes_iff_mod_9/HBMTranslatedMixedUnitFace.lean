import HBMTranslatedRealUnitFace

/-! The cubic mixed signature has one real embedding u and a conjugate pair
v±iw. The normalized real place is measured by 2 log|u|−log(v²+w²).
This gives its thickened unit-cone boundary in arbitrary lattice charts. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedMixedUnitFace
open Finset Matrix HBMTranslatedGridBoundary HBMTranslatedPolynomialBoundary HBMTranslatedRealUnitFace
open scoped Matrix Classical
variable {n : ℕ}

def radius (M : Matrix (Fin 3) (Fin n) ℝ) := (form M 1)^2+(form M 2)^2

theorem radius_eval (M : Matrix (Fin 3) (Fin n) ℝ) (x : Grid n) :
    atGrid (radius M) x=(atGrid (form M 1) x)^2+(atGrid (form M 2) x)^2 := by simp [radius,atGrid]

theorem partial_radius (M : Matrix (Fin 3) (Fin n) ℝ) (x : Grid n) (j : Fin n) :
    atGrid (MvPolynomial.pderiv j (radius M)) x=
      2*(atGrid (form M 1) x)*M 1 j+2*(atGrid (form M 2) x)*M 2 j := by
  dsimp [radius]
  simp only [map_add,MvPolynomial.pderiv_pow,show (2:ℕ)-1=1 by decide,pow_one]
  dsimp only [atGrid]
  rw [map_add,map_mul,map_mul,map_mul,map_mul,map_natCast]
  have first := partial_form M x 1 j
  have second := partial_form M x 2 j
  dsimp only [atGrid] at first second
  rw [first,second]
  norm_num

/-- The coefficients 2 and −1 give the source face. Any nonzero coefficient
on the real place gives the same bound with its own constant. -/
theorem face (M : Matrix (Fin 3) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ) (inv : M*Z=1)
    (a b H : ℝ) (nz : a≠0) : ∃ C : ℕ,∀ (T : ℕ),0<T → ∀ (U : Finset (Grid n)) (z : ℝ),
    let L (x : Grid n) := M *ᵥ (fun j => (x j:ℝ))
    let Q (x : Grid n) := (L x 1)^2+(L x 2)^2
    (∀ x∈U,∀ j,(x j).natAbs≤T) → (∀ x∈U,L x 0≠0 ∧ Q x≠0) →
    (∀ x∈U,|a*Real.log (L x 0)+b*Real.log (Q x)-z|≤H/(T:ℝ)) → U.card≤C*(2*T+1)^(n-1) := by
  obtain ⟨c,cp,sl⟩ := pull_slope M Z inv 0 a nz
  let p : Fin 3→Form n := ![form M 0,radius M,1]
  let coeff : Fin 3→ℝ := ![a,b,0]
  obtain ⟨C,bnd⟩ := HBMTranslatedLogarithmicFace.regular coeff p c H cp
  refine ⟨C,?_⟩
  intro T tp U z L Q ht non thin
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have cons (x : Grid n) : atGrid (1 : Form n) x=1 := map_one _
  have rad (x : Grid n) : atGrid (radius M) x=Q x := by rw [radius_eval,eval_form,eval_form]
  apply bnd T U (T:ℝ)⁻¹ z (inv_pos.2 tr) ht
  · intro x hx i
    fin_cases i
    · simpa [p,eval_form] using (non x hx).1
    · simpa [p,rad] using (non x hx).2
    · simp [p,cons]
  · intro x hx
    simpa [HBMTranslatedLogarithmicFace.value,Fin.sum_univ_three,coeff,p,rad,cons,eval_form,div_eq_mul_inv] using thin x hx
  intro x hx
  let r : Fin 3→ℝ := ![a/L x 0,2*b*L x 1/Q x,2*b*L x 2/Q x]
  have ge (j) : HBMTranslatedLogarithmicFace.gradient coeff p x j=(r ᵥ* M) j := by
    dsimp only [HBMTranslatedLogarithmicFace.gradient,vecMul,dotProduct]
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    change a*(atGrid (MvPolynomial.pderiv j (form M 0)) x/atGrid (form M 0) x)+
      b*(atGrid (MvPolynomial.pderiv j (radius M)) x/atGrid (radius M) x)+0*_=
      (a/L x 0)*M 0 j+(2*b*L x 1/Q x)*M 1 j+(2*b*L x 2/Q x)*M 2 j
    rw [zero_mul,add_zero,partial_form,partial_radius,rad,eval_form,eval_form,eval_form]
    dsimp only [L,Q];ring
  have bnd := sl T tp x r (ht x hx) (div_mul_cancel₀ a (non x hx).1)
  simpa only [ge] using bnd

#print axioms face
end ThreeCubesResearch.HBMTranslatedMixedUnitFace
