import Dec30IXHallRoot

/-! A homogeneous norm with a lift modulo a square. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1500000

/-- The homogeneous norm, with W as its value at s=1. -/
def R (m s : ℤ) : ℤ :=
  752734096*s^12 + 4379114832*m^1*s^11 + 10248313119*m^2*s^10 + 11599639004*m^3*s^9 +
    5280716664*m^4*s^8 - 613627800*m^5*s^7 - 690536684*m^6*s^6 + 215222424*m^7*s^5 -
    28556544*m^8*s^4 + 2071760*m^9*s^3 - 84816*m^10*s^2 + 1824*m^11*s - 16*m^12

theorem Rscale (u s : ℤ) : R (s*u) s = s^12 * W u := by
  unfold R W
  ring

theorem modR {m₁ m₂ s₁ s₂ w : ℤ} (hm : m₁ ≡ m₂ [ZMOD w])
    (hs : s₁ ≡ s₂ [ZMOD w]) : R m₁ s₁ ≡ R m₂ s₂ [ZMOD w] := by
  unfold R
  gcongr

theorem transport {w a b : ℤ} (h : a ≡ b [ZMOD w]) (hb : IsCoprime w b) :
    IsCoprime w a := by
  obtain ⟨i,j,e⟩ := hb
  obtain ⟨r,hr⟩ := h.dvd
  exact ⟨i+j*r,j,by linear_combination e - j*hr⟩

private theorem leading {m s w : ℤ} (hw : w ∣ R m s)
    (hm : IsCoprime w m) (h2 : IsCoprime w 4) : IsCoprime w s := by
  have g : R m s = s * (752734096*m^0*s^11 + 4379114832*m^1*s^10 + 10248313119*m^2*s^9 + 11599639004*m^3*s^8 +
      5280716664*m^4*s^7 - 613627800*m^5*s^6 - 690536684*m^6*s^5 + 215222424*m^7*s^4 -
      28556544*m^8*s^3 + 2071760*m^9*s^2 - 84816*m^10*s^1 + 1824*m^11*s^0) - 16*m^12 := by
    unfold R
    ring
  have h16 : IsCoprime w 16 := by
    convert h2.mul_right h2 using 1
    norm_num
  rw [g] at hw
  exact (transport (Int.modEq_iff_dvd.mpr hw).symm
    (h16.mul_right hm.pow_right)).of_mul_right_left

/-- The normalized modulus can be any divisor avoiding finitely many fixed primes. -/
theorem norm_lift {m s w : ℤ} (hw : w ∣ R m s)
    (hm : IsCoprime w m) (h : IsCoprime w bad) :
    ∃ r : ℤ, w ∣ P r ∧ m ≡ s * f r [ZMOD w^2] := by
  have h4 : IsCoprime w 4 :=
    h.of_mul_right_left.of_mul_right_left.of_mul_right_left.of_mul_right_left.of_mul_right_left
  have hs := leading hw hm h4
  obtain ⟨u,hu⟩ := solve hs m
  have hv : w ∣ W u := by
    apply hs.pow_right.dvd_of_dvd_mul_left (y := s^12)
    rw [← Rscale]
    exact (modR (Int.modEq_iff_dvd.mpr hu) (Int.ModEq.refl s)).dvd_iff.mpr hw
  exact paired_lift hv h hs hu

#print axioms norm_lift

end ThreeCubesResearch.IX.Hall
