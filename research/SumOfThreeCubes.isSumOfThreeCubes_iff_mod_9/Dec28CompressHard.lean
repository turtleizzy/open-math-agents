import Dec28CompressClasses

/-! The factor forced at all levels divisible by three exactly once. -/
namespace ThreeCubesResearch.Compress

variable {n a b j c t : ℤ}

def factor (t : ℤ) := t^2-t+1
def cofactor (a b j : ℤ) := 108*b^3 - a^3*L a b j^2*(L a b j+1)^3

theorem factor_dvd (a b j : ℤ) : factor (v a b j) ∣ L a b j :=
  ⟨v a b j+1,by unfold L factor;ring⟩

theorem product (he : 6*c=A a b j) :
    108*value a b j c=L a b j*cofactor a b j := by
  rw [←normalize he]
  unfold cofactor scaled A
  ring

theorem small_table : ∀ u b c : ZMod 9,
    3*(b^3*(1+u^3)-2*c^3)=0 → b^3*(1+u^3)-2*c^3≠0 → 3*u=0 := by
  decide +kernel

theorem hard (h : 3∣value a b j c) (hh : ¬9∣value a b j c) : 3∣v a b j := by
  have eq : (9:ℤ)∣3*value a b j c := by omega
  have a1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr eq
  have a2 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp hh
  unfold value L at a1 a2
  push_cast at a1 a2
  have e := small_table _ _ _ a1 a2
  have r : 9∣3*v a b j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by simpa using e)
  omega

theorem factor_cp (h : 3∣t) : IsCoprime (factor t) 324 := by
  have a : ¬2∣factor t := by
    obtain ⟨w,hw⟩ := Int.even_mul_pred_self t
    have f : factor t=w+w+1 := by unfold factor;linear_combination hw
    omega
  have b : ¬3∣factor t := by
    obtain ⟨r,rfl⟩ := h
    have f : factor (3*r)=3*(3*r^2-r)+1 := by unfold factor;ring
    omega
  rw [show (324:ℤ)=2^2*3^4 by decide]
  exact (Int.prime_two.coprime_iff_not_dvd.mpr a).symm.pow_right.mul_right
    (Int.prime_three.coprime_iff_not_dvd.mpr b).symm.pow_right

#print axioms hard

end ThreeCubesResearch.Compress
