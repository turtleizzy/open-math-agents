import Dec29MapThreeWeights
import Dec29RegDegreeColumns
import Dec29RegDegreeCoefficients

/-! Integrality of the universal branch and the reduction modulo three. -/
namespace ThreeCubesResearch.RegDegree

open ThreeCubesResearch.MapThree

theorem integral {i r k o n : ℤ} (hi : 0 ≤ i) (hr : 0 ≤ r)
    (hk : k ≤ 2) (hj : k ≤ i) (ho : o ≤ 2)
    (hw : -2  ≤  weight 0 0 i r k o n) :
    0  ≤  n ∧ (4  ≤  i+r → 1  ≤  n) := by
  unfold weight at hw
  simp only [zero_mul,sub_zero] at hw
  omega

theorem cube_lift {a b : ℤ} (h : 3 ∣ a-b) : 9 ∣ a^3-b^3 := by
  obtain ⟨k,hk⟩ := h
  rw [show a=b+3*k by omega]
  exact ⟨b^2*k+3*b*k^2+3*k^3,by ring⟩

theorem little_input {A B C a b c s : ℤ} {q : ℕ}
    (hs : s=1 ∨ s=2)
    (hA : 3 ∣ A-s^q*a) (hB : 3 ∣ B-s^q*b) (hC : 3 ∣ C-s^q*c)
    (hf : A^3+B^3+C^3=s^(1+3*q)) :
    9 ∣ a^3+b^3+c^3-s := by
  have h := dvd_add (dvd_add (cube_lift hA) (cube_lift hB)) (cube_lift hC)
  rw [show A^3-(s^q*a)^3+(B^3-(s^q*b)^3)+(C^3-(s^q*c)^3) =
      -(s^q)^3*(a^3+b^3+c^3-s) by
    rw [pow_add,pow_one,mul_comm 3 q,pow_mul] at hf
    linear_combination hf] at h
  have hu : IsCoprime (9:ℤ) s := by
    rcases hs with rfl|rfl
    · exact ⟨0,1,by decide⟩
    · exact ⟨1,-4,by decide⟩
  have ht : IsCoprime (9:ℤ) ((s^q)^3) := hu.pow_right.pow_right
  rw [neg_mul, dvd_neg] at h
  exact ht.dvd_of_dvd_mul_left h

#print axioms integral
#print axioms cube_lift
#print axioms little_input

end ThreeCubesResearch.RegDegree
