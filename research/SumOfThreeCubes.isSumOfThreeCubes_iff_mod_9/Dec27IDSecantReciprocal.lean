import Dec27IDSecantCriterion

/-! For a prescribed level, a gap at these denominators fixes a finite
list of possible pair sums through an explicit positive integer. -/
namespace ThreeCubesResearch.ID.Secant

variable {n d U V E F T m : ℤ}

theorem norm_dvd (hd : Odd d) (hc : IsCoprime (U-V) d)
    (h : 4*U^3-d*E^2=4*V^3-d*F^2) : d∣U^2+U*V+V^2 := by
  obtain ⟨k,hk⟩ := hd
  have h₂ : IsCoprime d 2 := ⟨1,-k,by omega⟩
  have hu : IsCoprime d (4*(U-V)) := (show IsCoprime d (2^2) from h₂.pow_right).mul_right hc.symm
  apply hu.dvd_of_dvd_mul_left
  exact ⟨E^2-F^2,by linear_combination h⟩

theorem trace (hd : Odd d) (hN : d∣U^2+U*V+V^2)
    (h : 4*V^3-d*F^2=27*T^6*(4*n+d^3)) :
    d∣(U-V)^2*(U+V)-81*n*T^6 := by
  obtain ⟨k,hk⟩ := hd
  have h₂ : IsCoprime d 2 := ⟨1,-k,by omega⟩
  obtain ⟨s,hs⟩ := hN
  apply (show IsCoprime d (2^2) from h₂.pow_right).dvd_of_dvd_mul_left
  exact ⟨4*(U-2*V)*s+3*F^2+81*T^6*d^2,by linear_combination 4*(U-2*V)*hs+3*h⟩

theorem sixth (hd : Odd d) (hc : IsCoprime (U-V) d)
    (h₁ : 4*U^3-d*E^2=27*T^6*(4*n+d^3))
    (h₂ : 4*V^3-d*F^2=27*T^6*(4*n+d^3)) :
    d∣(U-V)^6+19683*n^2*T^12 := by
  have hN := norm_dvd hd hc (h₁.trans h₂.symm)
  obtain ⟨k,hk⟩ := trace hd hN h₂
  obtain ⟨s,hs⟩ := hN
  refine ⟨4*(U-V)^4*s-3*k*((U-V)^2*(U+V)+81*n*T^6),?_⟩
  linear_combination 4*(U-V)^4*hs-3*((U-V)^2*(U+V)+81*n*T^6)*hk

theorem abscissa {r z : ℤ} (hd : Odd d) (hc : IsCoprime d (3*T))
    (hN : d∣U^2+U*V+V^2)
    (h : 4*V^3-d*F^2=27*T^6*(4*n+d^3)) (hz : Z d U V r=3*T^2*z) :
    d∣(U-V)^2*z+27*n*T^4 := by
  have hq : IsCoprime d (3*T^2) :=
    (show IsCoprime d ((3*T)^2) from hc.pow_right).of_isCoprime_of_dvd_right ⟨3,by ring⟩
  obtain ⟨k,hk⟩ := trace hd hN h
  apply hq.dvd_of_dvd_mul_left
  unfold Z at hz
  exact ⟨(U-V)^2*r^2-k,by linear_combination -hk-(U-V)^2*hz⟩

#print axioms sixth
#print axioms abscissa

end ThreeCubesResearch.ID.Secant
