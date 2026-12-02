import RamifiedSinglePrimeDirection

/-! Removing a common integral content preserves the square-discriminant
criterion for a quadratic of prime leading coefficient. -/

namespace ThreeCubesResearch.PrimeQuadraticContent

/-- If the leading coefficient is a prime after removing any common
content, a rationally split integral quadratic has an integral root. -/
theorem integer_root (g q M N S : ℤ) (gn : g≠0) (qp : Prime q)
    (gm : g∣M) (gc : g∣N) (square : S^2=M^2-4*(g*q)*N) :
    ∃ t : ℤ,(g*q)*t^2+M*t+N=0 := by
  obtain ⟨m,em⟩ := gm
  obtain ⟨c,ec⟩ := gc
  rw [em,ec] at square
  have factor : S^2=g^2*(m^2-4*q*c) := by linear_combination square
  obtain ⟨s,eq⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp (show g^2∣S^2 from ⟨_,factor⟩)
  have norm : s^2=m^2-4*q*c := by
    apply mul_left_cancel₀ (pow_ne_zero 2 gn)
    rw [eq] at factor
    linear_combination factor
  obtain ⟨t,root⟩ := RamifiedSinglePrimeDirection.integer_root q c m s qp norm
  exact ⟨t,by rw [em,ec];linear_combination g*root⟩

#print axioms integer_root
end ThreeCubesResearch.PrimeQuadraticContent
