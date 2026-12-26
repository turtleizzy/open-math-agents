import Dec26SexticBranches
import Mathlib.Algebra.Order.Ring.Abs

/-! Reading the rational family at an integral parameter value.
The norm equation and any specified pair-sum congruence are separate.
Only the exact pair sum gives a representation when the pair is nonzero. -/
namespace ThreeCubesResearch.SexticPair

variable {n x y z m : ℤ} {u d h w : ℚ}

structure Point (n x y z m : ℤ) (u d h w : ℚ) : Prop where
  nz : u≠0
  np : (n:ℚ)-u^3≠0
  nw : w≠0
  mult : (m:ℚ)=((n:ℚ)-u^3)*w^2
  third : ((n:ℚ)-u^3)*z=Z n u (A n u d h) (G d h) h
  sum : ((n:ℚ)-u^3)^2*w*(x+y)=S n u (A n u d h) (G d h) h
  diff : ((n:ℚ)-u^3)^2*w*(x-y)=D n u (A n u d h) (G d h) h

theorem Point.norm (f : Point n x y z m u d h w) :
    z^3+m*(x^2-x*y+y^2)=n := by
  have he := identity n u (A n u d h) (G d h) h
  rw [fixed f.nz,←f.third,←f.sum,←f.diff] at he
  have h : (z:ℚ)^3+m*((x:ℚ)^2-x*y+(y:ℚ)^2)=n := by
    rw [f.mult]
    apply mul_left_cancel₀ (show 4*((n:ℚ)-u^3)^3≠0 from mul_ne_zero (by decide) (pow_ne_zero 3 f.np))
    linear_combination he
  exact_mod_cast h

theorem Point.gap (f : Point n x y z m u d h w) :
    x^3+y^3+z^3-n=(x+y-m)*(x^2-x*y+y^2) := by
  linear_combination f.norm

theorem Point.cube (f : Point n x y z m u d h w) :
    x+y=m ↔ S n u (A n u d h) (G d h) h=(((n:ℚ)-u^3)*w)^3 := by
  rw [←f.sum,show (((n:ℚ)-u^3)*w)^3=((n:ℚ)-u^3)^2*w*(m:ℚ) by rw [f.mult];ring]
  rw [mul_right_inj' (mul_ne_zero (pow_ne_zero 2 f.np) f.nw)]
  norm_cast

/-- All conditions except the scalar cube equality are integral
specialization hypotheses. -/
theorem Point.exact_iff (f : Point n x y z m u d h w) (hn : ¬∃ r : ℤ, r^3=n) :
    x^3+y^3+z^3=n ↔ S n u (A n u d h) (G d h) h=(((n:ℚ)-u^3)*w)^3 := by
  have hq : x^2-x*y+y^2≠0 := by
    intro e
    exact hn ⟨z,by simpa [e] using f.norm⟩
  rw [←f.cube,←sub_eq_zero,f.gap,mul_eq_zero,or_iff_left hq,sub_eq_zero]

theorem Point.precision (f : Point n x y z m u d h w) {M : ℤ}
    (hm : M ∣ x+y-m) (hb : |x+y-m| < |M|) : x^3+y^3+z^3=n := by
  have he : x+y-m=0 := by
    by_contra e
    exact hb.not_ge (Int.le_of_dvd (abs_pos.mpr e) ((abs_dvd_abs _ _).mpr hm))
  exact sub_eq_zero.mp (by rw [f.gap,he,zero_mul])

#print axioms Point.exact_iff
#print axioms Point.precision
end ThreeCubesResearch.SexticPair
