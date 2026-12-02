import SectionOneChart
import RationalPolynomialGluing

/-! Reduced common denominators of a rational identity with linear cube sum
give uniform ideal certificates at all primitive parameter pairs. -/
namespace ThreeCubesResearch.ReducedSectionCertificate
open Polynomial EuclideanDomain

theorem rational_bezout (A : Fin 3 → ℚ[X]) (D : ℚ[X])
    (level : ∑ i,(A i)^3=X*D^3)
    (reduced : ∀ g : ℚ[X], (∀ i,g∣A i) → IsCoprime g D) :
    ∃ U : Fin 3 → ℚ[X], ∑ i,U i*A i=1 := by
  let B := EuclideanDomain.gcd (A 0) (A 1)
  let g := EuclideanDomain.gcd B (A 2)
  have gen : ∀ i,g∣A i := by
    intro i
    fin_cases i
    · exact (EuclideanDomain.gcd_dvd_left B _).trans (EuclideanDomain.gcd_dvd_left _ _)
    · exact (EuclideanDomain.gcd_dvd_left B _).trans (EuclideanDomain.gcd_dvd_right _ _)
    · exact EuclideanDomain.gcd_dvd_right B _
  obtain ⟨w,ew⟩ := (show g∣1 from (SectionProjectiveCharts.primitive_numerators level gen (reduced g gen)).dvd)
  let x := gcdA (A 0) (A 1)
  let y := gcdB (A 0) (A 1)
  let z := gcdA B (A 2)
  let s := gcdB B (A 2)
  have e₁ : B=A 0*x+A 1*y := gcd_eq_gcd_ab _ _
  have e₂ : g=B*z+A 2*s := gcd_eq_gcd_ab _ _
  refine ⟨![w*z*x,w*z*y,w*s],?_⟩
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change w*z*x*A 0+w*z*y*A 1+w*s*A 2=1
  linear_combination -ew-w*e₂-w*z*e₁

theorem clear_bezout (A : Fin 3 → ℤ[X]) (U : Fin 3 → ℚ[X])
    (eq : ∑ i,U i*(A i).map (Int.castRingHom ℚ)=1) :
    ∃ (c : ℕ) (V : Fin 3 → ℤ[X]), c≠0 ∧ ∑ i,V i*A i=C (c:ℤ) := by
  obtain ⟨c,hc,V,hV⟩ := RationalPolynomialGluing.clear_vector U
  refine ⟨c,V,hc,Polynomial.funext (fun t => ?_)⟩
  have e := congrArg (eval (t:ℚ)) eq
  simp only [Fin.sum_univ_three,eval_add,eval_mul,eval_one] at e
  have ev (i : Fin 3) :
      ((A i).map (Int.castRingHom ℚ)).eval (t:ℚ)=(((A i).eval t:ℤ):ℚ) := by
    exact eval_map_apply (Int.castRingHom ℚ) t
  simp only [ev] at e
  simp only [Fin.sum_univ_three,eval_add,eval_mul,eval_C]
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  simp only [hV]
  linear_combination (c:ℚ)*e

/-- A reduced rational section with maximum numerator degree d automatically
has uniformly bounded content on primitive integral parameter pairs. -/
theorem uniform_certificate (A : Fin 3 → ℤ[X]) (D : ℚ[X]) (d : ℕ) (j : Fin 3)
    (deg : ∀ i,(A i).natDegree≤d) (top : (A j).coeff d≠0)
    (level : ∑ i,((A i).map (Int.castRingHom ℚ))^3=X*D^3)
    (reduced : ∀ g : ℚ[X], (∀ i,g∣(A i).map (Int.castRingHom ℚ)) → IsCoprime g D) :
    ∃ L : ℤ, L≠0 ∧ ∀ a b : ℤ, IsCoprime a b → ∃ W : Fin 3 → ℤ,
      ∑ i,W i*SectionProjectiveCharts.value (A i) d a b=L := by
  obtain ⟨U,hU⟩ := rational_bezout _ D level reduced
  obtain ⟨c,V,hc,e⟩ := clear_bezout A U hU
  let k := (V 0).natDegree+(V 1).natDegree+(V 2).natDegree
  have du : ∀ i,(V i).natDegree≤k := by intro i; fin_cases i <;> dsimp [k] <;> omega
  have nc : (c:ℤ)≠0 := by exact_mod_cast hc
  exact ⟨_,mul_ne_zero (mul_ne_zero nc (pow_ne_zero _ top)) nc,fun a b cp =>
    SectionOneChart.single_chart A V d k c j deg du e a b cp⟩

#print axioms uniform_certificate
#print axioms rational_bezout
#print axioms clear_bezout
end ThreeCubesResearch.ReducedSectionCertificate
