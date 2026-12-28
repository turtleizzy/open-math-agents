import Dec28SampleOdd
import Dec28SampleLower

/-! The two remaining factors have no rational zeros with the prescribed large denominator. -/
namespace ThreeCubesResearch.SampleHeight

open CubicBalance CubicBalance.SkewAlgebra

variable {n k : ℤ}

theorem leading (cop : IsCoprime k n) (pk : 160<k) {m : ℤ}
    (p : 0<m) (u : m≤32768) (j : ℕ) (d : k^3 ∣ n^j*m) : False := by
  have l := pow_lt_pow_left₀ pk (by decide) (by decide : (3:ℕ)≠0)
  have v := Int.le_of_dvd p ((cop.pow_left.pow_right).dvd_of_dvd_mul_left d)
  omega

theorem ten_ne (cop : IsCoprime k n) (pk : 160<k) :
    ten ((n:ℚ)/k^3)≠0 := by
  intro z
  have h : (k:ℚ)≠0 := by exact_mod_cast (show k≠0 by omega)
  apply leading cop pk (m:=32768) (by decide) (by decide) 10
  refine ⟨3014656*n^9+163840*n^8*k^3+12544000*n^7*k^6-23558144*n^6*k^9-
    5735168*n^5*k^12-1086848*n^4*k^15+370240*n^3*k^18-28472*n^2*k^21-
    252*n*k^24+9*k^27,?_⟩
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  unfold ten at z
  field_simp at z
  linear_combination z

theorem five_ne (cop : IsCoprime k n) (pk : 160<k) :
    five ((n:ℚ)/k^3)≠0 := by
  intro z
  have h : (k:ℚ)≠0 := by exact_mod_cast (show k≠0 by omega)
  apply leading cop pk (m:=64) (by decide) (by decide) 5
  refine ⟨3872*n^4+12584*n^3*k^3+2836*n^2*k^6+457*n*k^9-2*k^12,?_⟩
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  unfold five at z
  field_simp at z
  linear_combination z

#print axioms ten_ne
#print axioms five_ne

end ThreeCubesResearch.SampleHeight
