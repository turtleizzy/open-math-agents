import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! Residue identity for a polynomial coordinate whose Gauss direction is a flex.
The geometric specialization which supplies this hypothesis is in the accompanying note. -/
namespace ThreeCubesResearch.RamifiedRulingDenominator

private theorem linearized {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {q k J H A B U V : R} (hq : q≠0) (pq : φ q=0) (pu : φ U=0)
    (pj : φ J≠0) (first : A^3=q*U) (second : B+J*H=q*V)
    (surface : A^3+B^3+(J*H)^3=q*k*J^3) :
    φ k*φ J=3*(φ H)^2*φ V := by
  have eq : q*(k*J^3)=q*(U+V*(B^2-B*(J*H)+(J*H)^2)) := by
    linear_combination first - surface + (B^2-B*(J*H)+(J*H)^2)*second
  have red := congrArg φ (mul_left_cancel₀ hq eq)
  have rb := congrArg φ second
  simp only [map_mul,map_add,pq,zero_mul] at rb
  have rb' : φ B= -(φ J*φ H) := eq_neg_of_add_eq_zero_left rb
  simp only [map_pow,map_mul,map_add,map_sub,pu,zero_add,rb'] at red
  apply mul_left_cancel₀ (pow_ne_zero 2 pj)
  linear_combination red

/-- Once the cubic valuation has been removed, a unit target coefficient forces
    the square of the polynomial coordinate to divide the common denominator. -/
theorem square_dvd_denominator {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {q k J H A B U V : R} (hq : q≠0) (pq : φ q=0) (pu : φ U=0)
    (pj : φ J≠0) (pk : IsUnit (φ k)) (first : A^3=q*U) (second : B+J*H=q*V)
    (surface : A^3+B^3+(J*H)^3=q*k*J^3) : (φ H)^2∣φ J := by
  have id := linearized φ hq pq pu pj first second surface
  obtain ⟨w,hw⟩ := pk
  rw [←hw] at id
  exact ⟨(↑w⁻¹:S)*3*φ V,by
    calc
      φ J = (↑w⁻¹:S)*((w:S)*φ J) := by rw [←mul_assoc,w.inv_mul,one_mul]
      _ = _ := by rw [id]; ring⟩

/-- A primitive integral example in the class of points with no flex reduction at 19. -/
theorem example_nonflex : Nat.Prime 173 ∧ (1:ℤ)^3+16^3+25^3=114*173 ∧
    ¬(19:ℤ)∣1*16*25 := ⟨by norm_num, by norm_num, by decide⟩

#print axioms square_dvd_denominator
#print axioms example_nonflex
end ThreeCubesResearch.RamifiedRulingDenominator
