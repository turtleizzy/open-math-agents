module

public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact integer denominator of the parameter of a radial double. -/
namespace ThreeCubesResearch.RadialIntegralHalfParameters

/-- The integer parameter arising from the product of the sum and squared
difference of the first two coordinates of an integral double. -/
public theorem denominator {a b n : ℤ} (primitive : IsCoprime a b) :
    let s := 2*a+b
    let f := a^2+4*a*b+b^2
    b*s^3 ∣ n*f^2 ↔ if 3 ∣ s then b*s^3 ∣ 9*n else b*s^3 ∣ n := by
  dsimp only
  let s := 2*a+b
  let f := a^2+4*a*b+b^2
  change b*s^3 ∣ n*f^2 ↔ if 3 ∣ s then b*s^3 ∣ 9*n else b*s^3 ∣ n
  have sb : IsCoprime s a := by
    rw [show s = b+a*2 by dsimp [s]; ring]
    exact (primitive.add_mul_left_right 2).symm
  have bf : IsCoprime b f := by
    rw [show f = a^2+b*(4*a+b) by dsimp [f]; ring]
    exact (show IsCoprime b (a^2) from primitive.symm.pow_right).add_mul_left_right (4*a+b)
  by_cases three : 3 ∣ s
  · rw [if_pos three]
    obtain ⟨t, ht⟩ := three
    let g := s*t-a^2
    have fs : f = s^2-3*a^2 := by dsimp [f,s]; ring
    have fg : f=3*g := by dsimp only [g]; linear_combination fs + s * ht
    have bg : IsCoprime b g := bf.of_isCoprime_of_dvd_right ⟨3,by rw [fg]; ring⟩
    have sg : IsCoprime s g := by
      rw [show g = -(a^2)+s*t by dsimp [g]; ring]
      exact ((IsCoprime.neg_right_iff _ _).2 (show IsCoprime s (a^2) from sb.pow_right)).add_mul_left_right t
    have co : IsCoprime (b*s^3) (g^2) := (bg.mul_left (show IsCoprime (s^3) g from sg.pow_left)).pow_right
    rw [show n*f^2=(9*n)*g^2 by rw [fg]; ring]
    exact ⟨co.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  · rw [if_neg three]
    have cp : IsCoprime s (3:ℤ) := by
      rcases (show s%3=1 ∨ s%3=2 by omega) with h | h
      · exact ⟨1,-(s/3),by omega⟩
      · exact ⟨-1,s/3+1,by omega⟩
    have sg : IsCoprime s f := by
      rw [show f = -(3*a^2)+s*s by dsimp [f,s]; ring]
      exact ((IsCoprime.neg_right_iff _ _).2 (cp.mul_right (show IsCoprime s (a^2) from sb.pow_right))).add_mul_left_right s
    have co : IsCoprime (b*s^3) (f^2) := (bf.mul_left (show IsCoprime (s^3) f from sg.pow_left)).pow_right
    exact ⟨co.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

/-- On a cubefree level the signed linear factor of a radial half is one
of four integers, independently of the chosen marked plane. -/
public theorem four_values {a b n : ℤ} (primitive : IsCoprime a b)
    (cubefree : ∀ s : ℤ, s^3 ∣ n → IsUnit s)
    (integral : b*(2*a+b)^3 ∣ n*(a^2+4*a*b+b^2)^2) :
    2*a+b = -3 ∨ 2*a+b = -1 ∨ 2*a+b = 1 ∨ 2*a+b = 3 := by
  let s := 2*a+b
  change s = -3 ∨ s = -1 ∨ s = 1 ∨ s = 3
  have h := (denominator (n:=n) primitive).mp integral
  change (if 3 ∣ s then b*s^3 ∣ 9*n else b*s^3 ∣ n) at h
  by_cases d : 3 ∣ s
  · rw [if_pos d] at h
    obtain ⟨t, ht⟩ := d
    obtain ⟨w, hw⟩ := h
    rw [ht] at hw
    have eq : n = t^3*(3*b*w) := by
      apply mul_left_cancel₀ (show (9:ℤ)≠0 by decide)
      linear_combination hw
    rcases Int.isUnit_iff.mp (cubefree t ⟨_,eq⟩) with h | h <;> rw [h] at ht <;> omega
  · rw [if_neg d] at h
    have u := cubefree s ((dvd_mul_left _ _).trans h)
    rcases Int.isUnit_iff.mp u with h | h <;> omega

end ThreeCubesResearch.RadialIntegralHalfParameters

#print axioms ThreeCubesResearch.RadialIntegralHalfParameters.denominator
#print axioms ThreeCubesResearch.RadialIntegralHalfParameters.four_values
