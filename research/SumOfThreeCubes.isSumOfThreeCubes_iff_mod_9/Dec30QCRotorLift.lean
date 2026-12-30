import Dec30QCRotorCircle

/-! Odd-prime valuation control and a linear sequence of rotations. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


theorem local_order {p h L n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hv : padicValNat p n = h) {t : T} (ht : addOrderOf t = p^(h+L)) :
    addOrderOf (n • t) = p^L := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,rfl⟩ := (padicValNat_dvd_iff_le (n:=h) hn).mpr hv.ge
  have ha : ¬p ∣ a := by
    intro hd
    have hc := (padicValNat_dvd_iff_le (n:=h+1) hn).mp (by
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ hd)
    omega
  rw [addOrderOf_nsmul' _ hn, ht, pow_add, Nat.gcd_mul_left,
    ((hp.coprime_iff_not_dvd.mpr ha).pow_left L).gcd_eq_one, mul_one]
  exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)

theorem progression {n : ℕ} {t : T} (he : n • (n • t) = 0) (j : ℕ) :
    (n+1)^j • t = t + j • (n • t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, ih, add_smul, smul_add, smul_comm n j, he,
      smul_zero, add_zero, one_smul, add_smul, one_smul]
    abel

theorem rotate {p h L c : ℕ} (hp : p.Prime) (hl : L ≤ h) (hc : 1 < c)
    (hv : padicValNat p (c-1) = h) {t : T} (ht : addOrderOf t = p^(h+L)) (w : T) :
    ∃ j : ℕ, dist (c^j • t) w ≤ 1 / ((p:ℝ)^L) := by
  have hz := local_order hp (Nat.sub_ne_zero_of_lt hc) hv ht
  obtain ⟨j,_,hj⟩ := circle_grid (pow_pos hp.pos _) hz (w-t)
  have he : (c-1) • ((c-1) • t) = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hz]
    exact (pow_dvd_pow p hl).trans (by rw [← hv]; exact pow_padicValNat_dvd)
  have e := progression he j
  rw [Nat.sub_add_cancel hc.le] at e
  refine ⟨j,?_⟩
  rw [e, dist_eq_norm]
  rw [dist_eq_norm, Nat.cast_pow] at hj
  convert hj using 2
  abel

#print axioms rotate

end
end Rotor

end ThreeCubesResearch.QC
