import Dec27IDRadialDouble

/-! An exact power-of-two order over the prime field from every Pell factor. -/
namespace ThreeCubesResearch.ID.Radial
open WeierstrassCurve.Affine CollinearMarkDivision

variable {p : ℕ} [Fact p.Prime] (R : Rates)

private theorem first_factors (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3)
    {i : ℕ} (hd : (p:ℤ)∣R.l (i+1)) :
    ¬ (p:ℤ)∣4*R.m 0+5*R.l 0 := by
  intro h
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have all (j : ℕ) : Fixed (p:ℤ) (R.m j) (R.l j) := by
    induction j with
    | zero => exact .inr h
    | succ j ih =>
      rw [R.nm,R.nl]
      exact fixed_next ih
  rw [R.nl] at hd
  exact fixed_unit pr h2 h3 (R.good pr h2 h3 i) (all _) hd

private theorem first_diff (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3)
    {i : ℕ} (hd : (p:ℤ)∣R.l (i+1)) : ¬ (p:ℤ)∣R.m 0-R.l 0 := by
  intro h
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have all (j : ℕ) : (p:ℤ)∣R.m j-R.l j := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [R.nm,R.nl,nextM,add_sub_cancel_left,gap]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ih _) _
  exact R.good pr h2 h3 (i+1) ⟨by simpa using dvd_add (all (i+1)) hd,hd⟩

theorem Rates.double_at {b : ZMod p} (P : (short b).Point) (hb : b≠0)
    (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3) (ht : Tracks (R.m 0:ZMod p) (R.l 0) P)
    {i : ℕ} (hd : (p:ℤ)∣R.l i) {j : ℕ} (hj : j ≤ i) :
    Tracks (R.m j:ZMod p) (R.l j) (((2:ℕ)^j) • P) := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h2' : (2:ZMod p)≠0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).not.mpr h2
  have h3' : (3:ZMod p)≠0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).not.mpr h3
  induction j with
  | zero => simpa using ht
  | succ j ih =>
    have hl : (R.l j:ZMod p)≠0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr
      intro hh
      exact R.later pr h2 h3 hh hj hd
    rw [pow_succ',mul_smul]
    apply double h2' h3' hb hl (ih (by omega))
    · rw [R.nm,R.nl]
      simpa using congrArg (fun a : ℤ => (a:ZMod p)) (fixed_factor (R.m j) (R.l j))
    · rw [R.nm,R.nl,nextM,gap]
      push_cast
      ring

theorem Rates.order (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3) (i : ℕ)
    (h : (p:ℤ)∣D (R.m i) (R.l i)) :
    ∃ b : ZMod p, b≠0 ∧ ∃ P : (short b).Point, addOrderOf P=2^(i+2) := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h2' : (2:ZMod p)≠0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).not.mpr h2
  have h3' : (3:ZMod p)≠0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).not.mpr h3
  have hd : (p:ℤ)∣R.l (i+1) := by
    rw [R.nl,nextL]
    exact dvd_pow h (by decide : 2≠0)
  have hl : (R.l 0:ZMod p)≠0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr
    intro hh
    exact R.later pr h2 h3 hh (by omega : 0 < i+1) hd
  have hc : 4*(R.m 0:ZMod p)+5*(R.l 0:ZMod p)≠0 := by
    have hc := first_factors R h2 h3 hd
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr hc
  have hm : (R.m 0:ZMod p)-R.l 0≠0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr (first_diff R h2 h3 hd)
  obtain ⟨b,hb,P,ht⟩ := seed h2' h3' hl hm hc
  have hm' : (R.m (i+1):ZMod p)≠0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr
    exact fun h => R.good pr h2 h3 _ ⟨h,hd⟩
  have top := R.double_at P hb h2 h3 ht hd (le_refl _)
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd] at top
  have ho := order_at_pole h2' hm' top
  obtain ⟨hz,hne⟩ := addOrderOf_eq_prime_iff.mp ho
  refine ⟨b,hb,P,addOrderOf_eq_prime_pow hne ?_⟩
  rw [pow_succ',mul_smul]
  exact hz

#print axioms Rates.double_at
#print axioms Rates.order

end ThreeCubesResearch.ID.Radial
