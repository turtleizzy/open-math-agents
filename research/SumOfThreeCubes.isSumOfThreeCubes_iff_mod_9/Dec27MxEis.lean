import Dec27MxExact
import EisensteinResidual

/-! Isolate the cube in the numerator in the same Eisenstein orientation at
all primes of the denominator. -/
namespace ThreeCubesResearch.GUCone.Approx
open EisensteinResidual QuadraticAlgebra

variable {u v e g y n k w : ℤ} {A C : Eis}

private theorem descend {a b : ℤ}
    (h : algebraMap ℤ Eis a ∣ algebraMap ℤ Eis b) : a∣b := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t.re,by simpa [re_mul] using congrArg QuadraticAlgebra.re ht⟩

theorem separate (h3 : IsCoprime e 3) (hv : IsCoprime e v) :
    IsCoprime (algebraMap ℤ Eis e) ((⟨-u,v⟩:Eis)-star (⟨-u,v⟩:Eis)) := by
  let D : Eis := (⟨-u,v⟩:Eis)-star (⟨-u,v⟩:Eis)
  have he : D^2=algebraMap ℤ Eis (-(3*v^2)) := by
    ext <;> simp [D,sq,re_mul,im_mul] <;> ring
  have hp : IsCoprime (algebraMap ℤ Eis e) (D*D) := by
    rw [←sq,he]
    exact ((h3.mul_right hv.pow_right).neg_right).map _
  exact hp.of_mul_right_left

theorem norm_extract (he : 0<e) (hn : e^3∣A.norm)
    (hc : IsCoprime (algebraMap ℤ Eis e) (A-star A)) :
    ∃ B : Eis, B.norm=e ∧ B^3∣A ∧ IsCoprime B (star B) := by
  let E := algebraMap ℤ Eis e
  let B := IsBezout.gcd E A
  have ed : B∣E := IsBezout.gcd_dvd_left E A
  have ad : B∣A := IsBezout.gcd_dvd_right E A
  have ec : star E=E := by simp [E]
  have es : star B∣E := by
    simpa only [starRingEnd_apply,ec] using _root_.map_dvd (starRingEnd Eis) ed
  have as' : star B∣star A := by
    simpa only [starRingEnd_apply] using _root_.map_dvd (starRingEnd Eis) ad
  have ca : IsCoprime B (star A) := by
    obtain ⟨t,ht⟩ := ad
    have h := (hc.of_isCoprime_of_dvd_left ed).add_mul_left_right (-t)
    rw [show A-star A+B*(-t)= -(star A) by linear_combination ht] at h
    simpa using h.neg_right
  have cb := ca.of_isCoprime_of_dvd_right as'
  have d3 : E^3∣A*star A := by
    rw [←algebraMap_norm_eq_mul_star]
    simpa only [map_pow,E] using _root_.map_dvd (algebraMap ℤ Eis) hn
  refine ⟨B,Int.dvd_antisymm (norm_nonneg _) he.le ?_ ?_,
    ca.pow_left.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd ed 3).trans d3),cb⟩
  · apply descend
    rw [algebraMap_norm_eq_mul_star]
    exact cb.mul_dvd ed es
  apply descend
  rw [algebraMap_norm_eq_mul_star]
  obtain ⟨a,b,ha⟩ := IsBezout.gcd_eq_sum E A
  have ht : E ∣ A*star A := (dvd_pow_self _ (by decide : 3≠0)).trans d3
  obtain ⟨t,et⟩ := ht
  change E∣B*star B
  change _=B at ha
  rw [←ha,star_add,star_mul,star_mul,ec]
  refine ⟨a*E*star a+a*star A*star b+b*A*star a+b*t*star b,?_⟩
  linear_combination (b*star b)*et

#print axioms norm_extract
end ThreeCubesResearch.GUCone.Approx
