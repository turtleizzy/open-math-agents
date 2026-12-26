import Dec26FlexCore

/-! A positive primitive root of the quartic determines an integral
flex line. The factor 3 in the primitivity condition matters. -/
namespace ThreeCubesResearch.Flex

theorem square_of_product {v w u : ℤ} (hp : 0<v) (hc : IsCoprime v w)
    (e : v*w=u^2) : ∃ q : ℤ, v=q^2 := by
  have hn := (Int.isCoprime_iff_nat_coprime.mp hc).gcd_eq_one
  have he := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_pow] at he
  have hg : IsUnit (gcd v.natAbs w.natAbs) := by
    change IsUnit (Nat.gcd _ _)
    rw [hn]
    exact isUnit_one
  obtain ⟨q,eq⟩ := exists_eq_pow_of_mul_eq_pow hg he
  exact ⟨q,by simpa [Int.natAbs_of_nonneg hp.le] using congrArg (Nat.cast : ℕ → ℤ) eq⟩

theorem square {i j v : ℤ} (hv : 0<v) (hc : IsCoprime v (3*j))
    (e : quartic i j v=0) : ∃ q : ℤ, v=q^2 := by
  let w := j+(v^2-6*i)*v
  have he : v*w=3*i^2 := by
    unfold quartic at e
    unfold w
    linear_combination e
  have hw : IsCoprime v w := hc.of_mul_right_right.add_mul_right_right _
  obtain ⟨b,hb⟩ := hc.of_mul_right_left.symm.dvd_of_dvd_mul_left (show 3∣v*w from ⟨_,he⟩)
  rw [hb] at he hw
  exact square_of_product hv hw.of_mul_right_right (u:=i) (by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination he)

theorem root_iff_line {i j v : ℤ} (hv : 0<v) (hc : IsCoprime v (3*j)) :
    quartic i j v=0 ↔
    ∃ q b : ℤ, v=q^2 ∧ i=q*(b-q^3) ∧ j=3*b^2-4*q^6 := by
  refine ⟨fun e => ?_,?_⟩
  · obtain ⟨q,rfl⟩ := square hv hc e
    have d : q^2∣3*i^2 := ⟨j+(q^2)^3-6*i*q^2,by
      unfold quartic at e
      linear_combination -e⟩
    obtain ⟨a,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff
      (by decide : (2:ℕ)≠0)).mp (hc.of_mul_right_left.dvd_of_dvd_mul_left d)
    refine ⟨q,a+q^3,rfl,by ring,?_⟩
    apply mul_left_cancel₀ hv.ne'
    unfold quartic at e
    linear_combination e
  · rintro ⟨q,b,rfl,rfl,rfl⟩
    exact root q b

#print axioms square
#print axioms root_iff_line

end ThreeCubesResearch.Flex
