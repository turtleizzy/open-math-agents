import Dec30IXHallBounds

/-! The test integer is strictly between two consecutive squares. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1000000

variable {n b w t x H j A : ℤ}

theorem State.scale {L : ℤ} (d : State n A L b w) (pa : 0 < A)
    (ha : A ≤ b) (hb : 1000*|4*n| ≤ b) :
    b ≤ w ∧ b^72 ≤ A*w ∧ w ≤ 1000000000*b^72 := by
  have bp : 0 < b := by omega
  have h := norm_bound (hb.trans (mono bp (by decide : 1 ≤ 6)))
  rw [d.norm,show (b^6)^12=b^72 by ring] at h
  have e : A*b ≤ A*w := by
    calc
      A*b ≤ b*b := by gcongr
      _ = b^2 := by ring
      _ ≤ b^72 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ A*w := h.1
  have hw := le_of_mul_le_mul_left e pa
  exact ⟨hw,h.1,(le_mul_of_one_le_left (by omega : 0 ≤ w)
    (by omega : 1 ≤ A)).trans h.2⟩

theorem Bounds.gap (u : Bounds n b w t) (h : Row n b w t x H j) :
    b ≤ j ∧ 4*j < H := by
  obtain ⟨hh,hj,hj'⟩ := u.height h
  have hb := u.small
  have hl := u.lower
  have hu := u.window
  have bp : 0 < b := by omega
  have wp : 0 < w := by omega
  have wt := (mono wp (by decide : 1 ≤ 2)).trans hu
  have tp : 0 < t := by omega
  have a : 12*b ≤ b^6 := by
    calc
      _ ≤ b*b := by gcongr; omega
      _ = b^2 := by ring
      _ ≤ b^6 := pow_le_pow_right₀ (by omega) (by decide)
  have b0 : b ≤ j := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 12*w^2)
    calc
      _ = 12*b*w^2 := by ring
      _ ≤ b^6*t^5 := mul_le_mul a (hu.trans (mono tp (by decide))) (by positivity)
        (by positivity)
      _ ≤ _ := hj
  have small : 36*b^3 < w*t^7 := by
    have v : 36 < t^4 := by
      calc
        (36:ℤ) < 20^4 := by decide
        _ ≤ t^4 := by gcongr;omega
    calc
      _ < t^4*b^3 := by gcongr
      _ ≤ t^4*t^3 := by gcongr;omega
      _ = t^7 := by ring
      _ ≤ w*t^7 := le_mul_of_one_le_left (by positivity) (by omega)
  refine ⟨b0,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 9*w^2)
  calc
    _ = 36*(w^2*j) := by ring
    _ ≤ 36*(b^6*t^5) := by gcongr
    _ = (36*b^3)*(b^3*t^5) := by ring
    _ < (w*t^7)*(b^3*t^5) := by gcongr
    _ = w*(b^3*t^12) := by ring
    _ ≤ w*(9*w*H) := by gcongr
    _ = _ := by ring

#print axioms State.scale
#print axioms Bounds.gap

end ThreeCubesResearch.IX.Hall
