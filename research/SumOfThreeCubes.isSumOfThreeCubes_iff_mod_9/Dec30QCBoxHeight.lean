import Dec30QCBoxClass

/-! Converting three simultaneous rational squares into a smaller integral box. -/
namespace ThreeCubesResearch.QC

namespace Box

def HasBox (t : ℕ) : Prop :=
  ∃ s a b : ℕ, 0 < s ∧ 0 < a ∧ b^2 = s^2+a^2 ∧ t^2 = s^2+16*a^2

theorem square_mul {u : ℚ} {m n : ℕ} (h : u*n = m) (hu : IsSquare u) :
    IsSquare (m*n) := by
  apply Rat.isSquare_natCast_iff.mp
  rw [Nat.cast_mul,← h,mul_assoc,← sq]
  exact hu.mul (IsSquare.sq _)

theorem height {u : ℚ} {N D : ℕ} (hc : Class 1 u) (hN : 0 < N)
    (he : (u+16)*D = N) : ∃ t, HasBox t ∧ t^2 ≤ N := by
  obtain ⟨x,y,z,hx,_,_,h,hy,hz⟩ := hc
  rw [one_mul] at hy hz
  obtain ⟨m,n,hm,hn,hc,hef⟩ := split_fraction (show 0 < u by rw [h]; positivity)
  have hum : u*n = m := clear_fraction hn hef
  have huy : (u+1)*n = (↑(m+n):ℚ) := by push_cast; linear_combination hum
  have huz : (u+16)*n = (↑(m+16*n):ℚ) := by push_cast; linear_combination hum
  have hx' := square_mul hum ((isSquare_iff_exists_sq _).mpr ⟨x,h⟩)
  have hy' := square_mul huy ((isSquare_iff_exists_sq _).mpr ⟨y,hy⟩)
  have hz' := square_mul huz ((isSquare_iff_exists_sq _).mpr ⟨z,hz⟩)
  have hc₁ : (m+n).Coprime n := Nat.coprime_add_self_left.mpr hc
  have hc₂ : (m+16*n).Coprime n := (Nat.coprime_add_mul_right_left _ _ _).mpr hc
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp (split_square hc hx')
  rw [mul_comm] at hx'
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp (split_square hc.symm hx')
  obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp (split_square hc₁ hy')
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp (split_square hc₂ hz')
  refine ⟨t,⟨s,a,b,?_,?_,?_,?_⟩,?_⟩
  · exact Nat.pos_of_ne_zero (by intro e; rw [e] at hs; simp at hs; omega)
  · exact Nat.pos_of_ne_zero (by intro e; rw [e] at ha; simp at ha; omega)
  · rw [← hs,← ha,hb]
  · rw [← hs,← ha,ht]
  · rw [← ht]
    apply Nat.le_of_dvd hN (hc₂.dvd_of_dvd_mul_right ?_)
    refine ⟨D,?_⟩
    have ea : (N:ℚ)*n = (↑(m+16*n):ℚ)*D := by rw [← he,← huz];ring
    exact_mod_cast ea

#print axioms height

end Box

end ThreeCubesResearch.QC
