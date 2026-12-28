import Dec28CycloBase

/-! A small nonzero integer cannot have a prescribed cubic residue with sufficiently large modulus. -/
namespace ThreeCubesResearch.CycloGap

variable {C r H p M : ℤ}

theorem strict (h : 2≤C) (hr : C^8<r) (hp : C^16*r^3<p^2)
    (hm : M^2≤C^2) (up : H^2≤C^4*r) (lo : r≤C^4*H^2) (dv : p∣H^3-M) : False := by
  have hc : 0<C := by omega
  have hr' : 1≤r := by have := pow_pos hc 8;omega
  have q : C^2<H^2 := by
    by_contra! he
    have u : r≤C^6 := by
      calc
        _ ≤ C^4*H^2 := lo
        _ ≤ C^4*C^2 := by gcongr
        _ = C^6 := by ring
    exact (not_lt_of_ge (u.trans (pow_le_pow_right₀ (by omega) (by decide : 6≤8)))) hr
  have h6 : H^6≤C^12*r^3 := by
    rw [show H^6=(H^2)^3 by ring,show C^12*r^3=(C^4*r)^3 by ring]
    gcongr
  have m6 : M^2<H^6 := by
    have hu : 1≤H^2 := by have := pow_pos hc 2;omega
    have := pow_le_pow_right₀ hu (by decide : 1≤3)
    rw [pow_one,← pow_mul] at this
    exact lt_of_lt_of_le (hm.trans_lt q) this
  have he : (H^3-M)^2<p^2 := by
    calc
      _ ≤ 2*H^6+2*M^2 := by nlinarith only [sq_nonneg (H^3+M)]
      _ ≤ 4*(C^12*r^3) := by linarith
      _ ≤ C^4*(C^12*r^3) := by
        have : 4≤C^4 := (show 4≤(2:ℤ)^4 by decide).trans (by gcongr)
        gcongr
      _ = C^16*r^3 := by ring
      _ < p^2 := hp
  by_cases e : H^3-M=0
  · exact (not_lt_of_ge (by rw [← sub_eq_zero.mp e];ring_nf;exact le_rfl)) m6
  have u := Int.le_of_dvd (sq_pos_of_ne_zero e) (pow_dvd_pow_of_dvd dv 2)
  exact (not_lt_of_ge u) he

#print axioms strict

end ThreeCubesResearch.CycloGap
