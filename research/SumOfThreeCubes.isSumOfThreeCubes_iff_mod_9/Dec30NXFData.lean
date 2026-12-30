import Dec30NXFortyTwo

/-! Integrality of the two rational polynomials and their residues at the third part of the level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree42

theorem data {w : ℤ} (hw : w%3=1) : ∃ f g : ℤ, Data w f g := by
  let t := w/3
  have h : w=1+3*t := by unfold t; omega
  let u : ℤ :=
    2*t - 12*t^2 - 75*t^3 - 81*t^4 + 1134*t^5
     + 4374*t^6 + 5832*t^7 - 24786*t^8 - 105705*t^9 - 220887*t^10 - 39366*t^11
     + 695466*t^12 + 2361960*t^13 + 3838185*t^14 + 4605822*t^15 + 3188646*t^16 + 1594323*t^17
  let v : ℤ :=
    2*t + 21*t^2 + 21*t^3 - 711*t^4 - 3888*t^5
     - 5346*t^6 + 39366*t^7 + 228177*t^8 + 504468*t^9 - 216513*t^10 - 4592700*t^11
     - 14867226*t^12 - 22123692*t^13 + 1830519*t^14 + 105048171*t^15 + 298138401*t^16 + 530909559*t^17
     + 650483784*t^18 + 588305187*t^19 + 344373768*t^20 + 129140163*t^21
  refine ⟨1+9*u,-1+3*t+9*v,hw,?_,?_,⟨u,by ring⟩,⟨v,by omega⟩⟩
  · rw [h]
    unfold F P u
    ring
  rw [h]
  unfold G Q v
  ring

variable {w f g : ℤ}

theorem Data.at_w (h : Data w f g) : w ∣ f+27 ∧ w ∣ g+27 := by
  have cp : IsCoprime w 3 := ⟨1,-(w/3),by have := h.hw; omega⟩
  have c : IsCoprime w 9 := by simpa using (cp.pow_right (n:=2))
  constructor
  · apply c.dvd_of_dvd_mul_left
    refine ⟨P w,?_⟩
    have := h.i
    unfold F at this
    omega
  apply c.dvd_of_dvd_mul_left
  refine ⟨Q w,?_⟩
  have := h.j
  unfold G at this
  omega

#print axioms data
#print axioms Data.at_w
end Toric.Degree42

end ThreeCubesResearch.NX
