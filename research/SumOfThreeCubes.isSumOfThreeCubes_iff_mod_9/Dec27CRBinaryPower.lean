import Dec28BinaryBase
import PrimeDirectionPairContent

/-! An inert factor of exact multiplicity five must contribute at least
three powers to the sum in a two-cube representation. -/
namespace ThreeCubesResearch.BinaryRoot

variable {q r d y z : ℤ}

private theorem inert_both (hp : Prime q) (hi : q.natAbs%3=2)
    (h : q ∣ y^2-y*z+z^2) : q ∣ y ∧ q ∣ z := by
  have right (a b : ℤ) (d : q ∣ a^2-a*b+b^2) : q ∣ b := by
    have hq := Int.prime_iff_natAbs_prime.mp hp
    have e : (q.natAbs:ℤ)^1 ∣ InertResidualFactors.Q a b := by
      rw [pow_one,Int.natCast_natAbs,abs_dvd]
      exact d
    have k := PrimeDirectionPairContent.inert_norm hq hi a b 1 e
    rw [pow_one,Int.natCast_natAbs,abs_dvd] at k
    exact hp.dvd_of_dvd_pow k
  exact ⟨right z y (by rw [show z^2-z*y+y^2=y^2-y*z+z^2 by ring];exact h),right y z h⟩

private theorem nondivisor (hp : Prime q) (hi : q.natAbs%3=2)
    (hr : ¬q∣r) : ¬q∣q+3*r := by
  intro h
  have dv := (hp.dvd_or_dvd ((dvd_add_right (dvd_refl q)).mp h)).resolve_right hr
  have d : q.natAbs ∣ 3 := by simpa using Int.natAbs_dvd_natAbs.mpr dv
  have e := (Nat.prime_dvd_prime_iff_eq (Int.prime_iff_natAbs_prime.mp hp)
    Nat.prime_three).mp d
  omega

private theorem step_two (hp : Prime q) (hi : q.natAbs%3=2) (hd : ¬q∣d)
    (e : q^2*d=y^3+z^3) : q^2∣y+z := by
  have nd : ¬q ∣ y^2-y*z+z^2 := by
    intro h
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := inert_both hp hi h
    apply hd
    refine ⟨u^3+v^3,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    rw [e,hu,hv]
    ring
  have cp := hp.coprime_iff_not_dvd.mpr nd
  exact cp.pow_left.dvd_of_dvd_mul_right ⟨d,by linear_combination -e⟩

theorem sum_power (hp : Prime q) (hi : q.natAbs%3=2) (hd : ¬q∣d)
    (e : q^5*d=y^3+z^3) : q^3∣y+z := by
  by_cases h : q ∣ y^2-y*z+z^2
  · obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := inert_both hp hi h
    have hh : q^2*d=u^3+v^3 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
      rw [hu,hv] at e
      linear_combination e
    obtain ⟨t,ht⟩ := step_two hp hi hd hh
    exact ⟨t,by rw [hu,hv];linear_combination q*ht⟩
  have cp := hp.coprime_iff_not_dvd.mpr h
  have hv : q^5∣y+z := cp.pow_left.dvd_of_dvd_mul_right ⟨d,by linear_combination -e⟩
  exact dvd_trans (pow_dvd_pow q (by decide : 3≤5)) hv

theorem inert_bounds (hp : Prime q) (hi : q.natAbs%3=2) (hr : ¬q∣r)
    (e : q^5*(q+3*r)=y^3+z^3) :
    |q|^4≤4*(|q|+3*|r|) ∧
    3*y^2≤4*|q|^2*(|q|+3*|r|) ∧ 3*z^2≤4*|q|^2*(|q|+3*|r|) := by
  have hd := nondivisor hp hi hr
  have he : (y+z)*(y^2-y*z+z^2)=q^5*(q+3*r) := by linear_combination -e
  have hz : y+z ≠ 0 := by
    intro hz
    have hh : q+3*r ≠ 0 := fun hh => hd (hh ▸ dvd_zero _)
    exact mul_ne_zero (pow_ne_zero 5 hp.ne_zero) hh (by rw [←he,hz,zero_mul])
  have hq := abs_pos.mpr hp.ne_zero
  have hu : |q|^3≤|y+z| := by
    rw [←abs_pow]
    exact Int.le_of_dvd (abs_pos.mpr hz) ((abs_dvd_abs ..).mpr (sum_power hp hi hd e))
  have bound : y^2-y*z+z^2≤|q|^2*(|q|+3*|r|) := by
    apply le_of_mul_le_mul_left _ (pow_pos hq 3)
    have t : |q+3*r|≤|q|+3*|r| := by simpa [abs_mul] using abs_add_le q (3*r)
    calc
      _ ≤ |y+z| * |y^2-y*z+z^2| :=
        mul_le_mul hu (le_abs_self _) (by nlinarith [sq_nonneg (y-z)]) (abs_nonneg _)
      _ = |q|^5 * |q+3*r| := by rw [←abs_mul,he,abs_mul,abs_pow]
      _ ≤ |q|^5 * (|q|+3*|r|) := by gcongr
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (by positivity) hu 2
  rw [sq_abs] at hs
  refine ⟨?_,by nlinarith [sq_nonneg (y-2*z)],by nlinarith [sq_nonneg (z-2*y)]⟩
  apply le_of_mul_le_mul_left _ (pow_pos hq 2)
  nlinarith only [hs,bound,sq_nonneg (y-z)]

#print axioms sum_power
#print axioms inert_bounds
end ThreeCubesResearch.BinaryRoot
