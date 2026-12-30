import Dec30QCLineLift

/-! Clearing the two remaining coordinates with the same cubic relation. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {M N R S x y z n L e : ℤ}

theorem second_int (hf : Frame M N R S) (h : Test M N R S n L e) :
    R-2*S ∣ 1-(S-3*M^3)*e := by
  obtain ⟨a,ha⟩ : R-2*S ∣ P M N S * (1-(S-3*M^3)*e) := by
    refine ⟨6*M^3+R-S-3*M*(S-3*M^3)*L,?_⟩
    have hm := h.mark
    unfold P at hm ⊢
    linear_combination -hf.size - (S-3*M^3)*hm
  obtain ⟨b,hb⟩ : R-2*S ∣ 3*S*(1-(S-3*M^3)*e) := by
    refine ⟨a*e-(2+3*M*L)*(1-(S-3*M^3)*e),?_⟩
    linear_combination e*ha - (1-(S-3*M^3)*e)*h.mark
  have hc : IsCoprime N (3*S) := hf.cop.of_isCoprime_of_dvd_right ⟨M,by ring⟩
  obtain ⟨d,f,hdf⟩ := (show IsCoprime (N^3) (3*S) from hc.pow_left)
  refine ⟨d*(a+3*M^3*b)+f*b,?_⟩
  unfold P at ha
  linear_combination d*ha + (3*M^3*d+f)*hb - (1-(S-3*M^3)*e)*hdf

theorem tilt_ne (hf : Frame M N R S) : R-2*S ≠ 0 := by
  intro ht
  have h₃ : IsCoprime N 3 := hf.cop.of_isCoprime_of_dvd_right ⟨M*S,by ring⟩
  obtain ⟨a,b,hab⟩ := (show IsCoprime (N^3) 3 from h₃.pow_left)
  have : (3:ℤ) ∣ 1 := by
    refine ⟨b+a*S^2,?_⟩
    linear_combination -hab - a*hf.size + a*(R+S)*ht
  exact (by decide : ¬(3:ℤ)∣1) this

#print axioms second_int
#print axioms tilt_ne

end Line

end ThreeCubesResearch.QC
