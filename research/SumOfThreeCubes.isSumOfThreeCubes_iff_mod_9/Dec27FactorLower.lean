import Dec27FactorBounds

/-! Every nonzero vector in the indicated root lattice has size at least
a level-dependent constant times the pair sum to the 4/3 power. -/
namespace ThreeCubesResearch.FactorLattice
open ID.Divisor ReciprocalPlane

variable {s z x n p q a b : ℤ}

theorem norm_bound (hn : Noncube n) (a b : ℤ) :
    |a^3-n*b^3| ≤ |n| * (|a|+|b|)^3 := by
  have h : 1 ≤ |n| := Int.one_le_abs (by simpa using hn 0)
  apply le_trans (abs_sub _ _)
  rw [abs_pow,abs_mul,abs_pow]
  calc
    _ ≤ |n| * (|a|^3+|b|^3) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (by positivity) h) le_rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg n)
      have h0 : 0 ≤ 3*|a| * |b| * (|a|+|b|) := by positivity
      linarith only [h0]

theorem lower (hs : 0 < s) (hz : -s ≤ z) (hz' : 2*z ≤ -s)
    (hx : 0 ≤ x) (hy : x ≤ s) (hn : Noncube n)
    (h : x^3+(s-x)^3+z^3=n) (v : vec s z x p q a b) (hv : a≠0 ∨ b≠0) :
    s^4 ≤ 244*|n| * (|a|+|b|)^3 := by
  obtain ⟨hd,hA,hB,ht,hu⟩ := bounds hs hz hz' hx hy
  have hp := inverse_bound hs hd ht hB v.inverse.1
  have hq := inverse_bound hs hd hA hu v.inverse.2
  rw [add_comm |b| |a|] at hq
  let C := s*coeff s z x p q-n*mark p q
  have hrow : 0 < row s z x := (pow_pos hs 3).trans_le hd
  have hc : |s^3*C| ≤ |n| * (|a|+|b|)^3 := by
    apply le_trans _ (norm_bound hn a b)
    rw [transfer v h,abs_mul,abs_mul,abs_of_pos (pow_pos hs 3),abs_of_pos hrow]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg C)
  have he : s^4*coeff s z x p q=s^3*C+n*(s^3*mark p q) := by unfold C; ring
  have hl : s^4 ≤ |s^4*coeff s z x p q| := by
    rw [abs_mul,abs_of_pos (pow_pos hs 4)]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs (coeff_ne v h hn hv))
  rw [he] at hl
  have hu' := hl.trans (abs_add_le _ _)
  rw [abs_mul n] at hu'
  have hm := mul_le_mul_of_nonneg_left (mark_bound hp hq) (abs_nonneg n)
  linarith only [hc,hm,hu']

theorem root_bound (hs : 0 < s) (hz : -s ≤ z) (hz' : 2*z ≤ -s)
    (hx : 0 ≤ x) (hy : x ≤ s) (hn : Noncube n)
    (h : x^3+(s-x)^3+z^3=n) (hc : IsCoprime s (3*z))
    (hd : row s z x ∣ s*a-Q s z*b) (hv : a≠0 ∨ b≠0) :
    s^4 ≤ 244*|n| * (|a|+|b|)^3 := by
  obtain ⟨p,q,v⟩ := (lattice hs.ne' hc).mp hd
  exact lower hs hz hz' hx hy hn h v hv

#print axioms root_bound

end ThreeCubesResearch.FactorLattice
