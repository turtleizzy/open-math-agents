import Dec30QCRotorLift

/-! Large circle grids from powers with prescribed exponent divisibility. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


theorem power_net {p b : ℕ} (hp : p.Prime) (ho : Odd p) (hb : 1 < b)
    (hbp : b.Coprime p) (hk : 0 < k) (he : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ t w : T, addOrderOf t = p^m →
      ∃ u : ℕ, dist (b^(k*u) • t) w < ε := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (1 / ε)
    (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  let c := b^(k*p.totient)
  have hc : 1 < c := one_lt_pow₀ hb (Nat.mul_pos hk (Nat.totient_pos.mpr hp.pos)).ne'
  have hd : p ∣ c-1 := by
    rw [← Nat.modEq_iff_dvd' hc.le]
    unfold c
    rw [pow_mul]
    exact (Nat.ModEq.pow_totient (hbp.pow_left _)).symm
  have hu : ¬ p ∣ c := (hp.coprime_iff_not_dvd.mp (hbp.symm.pow_right _))
  let e := padicValNat p (c-1)
  refine ⟨e+L+L,fun m hm t w ht => ?_⟩
  let h := m-L
  let j := p^(h-e)
  have hj : 0 < j := pow_pos hp.pos _
  have hh : e + (h-e) = h := by dsimp [h]; omega
  have hv := padicValNat.pow_sub_pow ho hc hd hu hj.ne'
  rw [one_pow, show j = p^(h-e) by rfl, padicValNat.prime_pow] at hv
  rw [show m = h+L by dsimp [h]; omega] at ht
  obtain ⟨a,ha⟩ := rotate hp (show L ≤ h by dsimp [h]; omega)
      (one_lt_pow₀ hc hj.ne') (hv.trans hh) ht w
  refine ⟨p.totient * j * a,?_⟩
  rw [← mul_assoc, ← mul_assoc, pow_mul _ _ a, pow_mul _ _ j]
  exact ha.trans_lt ((div_lt_iff₀ (pow_pos (by exact_mod_cast hp.pos) _)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hL))

theorem act_mod {q a b : ℕ} {t : T} (ht : addOrderOf t = q)
    (h : a ≡ b [MOD q]) : a • t = b • t := by
  have base : ∀ x y : ℕ, x ≤ y → x ≡ y [MOD q] → x • t = y • t := by
    intro x y le hxy
    have hd := (Nat.modEq_iff_dvd' le).mp hxy
    rw [← ht, addOrderOf_dvd_iff_nsmul_eq_zero] at hd
    calc
      _ = x • t + (y-x) • t := by rw [hd,add_zero]
      _ = y • t := by rw [← add_smul,Nat.add_sub_of_le le]
  rcases le_total a b with ab | ba
  · exact base a b ab h
  · exact (base b a ba h.symm).symm

#print axioms power_net

end
end Rotor

end ThreeCubesResearch.QC
