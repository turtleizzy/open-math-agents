import Dec27IDSecantPrime

/-! The original disjoint denominators cancel from both coordinates of
the third intersection. -/
namespace ThreeCubesResearch.ID.Secant

def Z (d U V r : ℤ) := d*r^2-U-V
def W (d U V r s : ℤ) := s+2*d*r^3-3*r*(U+V)

variable {d a c U V r s : ℤ}

theorem clear_left (hc : IsCoprime (U-V) (3*a))
    (h : d*r*s=U^2+U*V+V^2) (hv : 3*a^2∣V) (hf : 9*a^3∣s-(U-V)*r) :
    3*a^2∣Z d U V r ∧ 9*a^3∣W d U V r s := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨f,hf⟩ := hf
  have h₂ : IsCoprime (3*a^2) (U-V) :=
    (show IsCoprime ((3*a)^2) (U-V) from hc.symm.pow_left).of_isCoprime_of_dvd_left
      ⟨3,by ring⟩
  have h₃ : IsCoprime (9*a^3) (U-V) :=
    (show IsCoprime ((3*a)^3) (U-V) from hc.symm.pow_left).of_isCoprime_of_dvd_left
      ⟨3,by ring⟩
  constructor
  · apply h₂.dvd_of_dvd_mul_left
    refine ⟨-3*a*f*d*r+v*(U+2*V),?_⟩
    unfold Z
    linear_combination h-d*r*hf+(U+2*V)*hv
  · apply h₃.dvd_of_dvd_mul_left
    refine ⟨(U-V-2*d*r^2)*f+6*a*r*v^2,?_⟩
    unfold W
    linear_combination 2*r*h+(U-V-2*d*r^2)*hf+6*r*(V+3*a^2*v)*hv

theorem clear_right (hc : IsCoprime (U-V) c)
    (h : d*r*s=U^2+U*V+V^2) (hu : c^2∣U) (he : c^3∣s+(U-V)*r) :
    c^2∣Z d U V r ∧ c^3∣W d U V r s := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨e,he⟩ := he
  constructor
  · apply (show IsCoprime (c^2) (U-V) from hc.symm.pow_left).dvd_of_dvd_mul_left
    refine ⟨d*r*c*e-u*(2*U+V),?_⟩
    unfold Z
    linear_combination -h+d*r*he-(2*U+V)*hu
  · apply (show IsCoprime (c^3) (U-V) from hc.symm.pow_left).dvd_of_dvd_mul_left
    refine ⟨(U-V+2*d*r^2)*e-6*c*r*u^2,?_⟩
    unfold W
    linear_combination -2*r*h+(U-V+2*d*r^2)*he-6*r*(U+c^2*u)*hu

theorem clear (hm : IsCoprime (U-V) (3*a*c)) (hc : IsCoprime (3*a) c)
    (h : d*r*s=U^2+U*V+V^2) (hv : 3*a^2∣V) (hu : c^2∣U)
    (hf : 9*a^3∣s-(U-V)*r) (he : c^3∣s+(U-V)*r) :
    3*(a*c)^2∣Z d U V r ∧ 9*(a*c)^3∣W d U V r s := by
  obtain ⟨h₁,h₂⟩ := clear_left hm.of_mul_right_left h hv hf
  obtain ⟨h₃,h₄⟩ := clear_right hm.of_mul_right_right h hu he
  have hd : IsCoprime (3*a^2) (c^2) :=
    (show IsCoprime ((3*a)^2) (c^2) from hc.pow_left.pow_right).of_isCoprime_of_dvd_left
      ⟨3,by ring⟩
  have hq : IsCoprime (9*a^3) (c^3) :=
    (show IsCoprime ((3*a)^3) (c^3) from hc.pow_left.pow_right).of_isCoprime_of_dvd_left
      ⟨3,by ring⟩
  rw [show 3*(a*c)^2=3*a^2*c^2 by ring,show 9*(a*c)^3=9*a^3*c^3 by ring]
  exact ⟨hd.mul_dvd h₁ h₃,hq.mul_dvd h₂ h₄⟩

#print axioms clear

end ThreeCubesResearch.ID.Secant
