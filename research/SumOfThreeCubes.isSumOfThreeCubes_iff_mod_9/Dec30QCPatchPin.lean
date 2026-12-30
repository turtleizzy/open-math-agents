import Dec30QCPatchMargin

/-! The linear charge at a short coefficient agrees exactly with the rational center. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec}

set_option exponentiation.threshold 6500 in
theorem Screen.discrepancy (s : Screen n T D A d X R Z)
    (a : Brief X q u) (hq : R < q) (w : q ≤ R^307) :
    |(d:ℤ)*dot u (A-D • T q)| ≤ (R:ℤ)^2000 := by
  have f := s.frame
  have dl : (d:ℤ) ≤ R := by exact_mod_cast s.dle
  have ul := a.size f.x
  have u0 := sz_nonneg u
  have v0 := sz_nonneg (A-D • T q)
  have e := Seven.dot_le u (A-D • T q)
  have k : ((3:ℤ)^3) ≤ R := (show (3:ℤ)^3 ≤ 100000 by decide).trans f.ir
  have b : (q:ℤ) ≤ (R:ℤ)^307 := by exact_mod_cast w
  apply le_of_not_gt
  intro bad
  apply (pow_lt_pow_left₀ bad (by positivity) (by decide : (3:ℕ) ≠ 0)).not_ge
  calc
    _ ≤ ((d:ℤ)*(3*sz u*sz (A-D • T q)))^3 := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      gcongr
    _ = (d:ℤ)^3*(3^3*sz u^3*sz (A-D • T q)^3) := by ring
    _ ≤ (R:ℤ)^3*(R*((q:ℤ)^2)^3*(R^5*q^4)) := by
      have := s.stretch hq
      gcongr
    _ = (R:ℤ)^9*q^10 := by ring
    _ ≤ (R:ℤ)^9*((R:ℤ)^307)^10 := by gcongr
    _ = (R:ℤ)^3079 := by rw [← pow_mul,← pow_add]
    _ ≤ ((R:ℤ)^2000)^3 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ f.one (by decide)

theorem Screen.pin (s : Screen n T D A d X R Z)
    (a : Brief X q u) (hq : R < q) (w : q ≤ R^307)
    (l : Seven.parallel q u (T q)) : dot u (A-D • T q)=0 := by
  have e : (d:ℤ)*dot u (A-D • T q)=0 := by
    apply s.frame.force _ (s.discrepancy a hq w)
    intro m pm b
    have h := a.freeze s.row hq s.growth l pm b
    have pq := Nat.zero_lt_of_lt hq
    have t := s.tests.mult s.row pm (b.trans s.frame.range) (mul_pos pq pm)
      (dvd_mul_left m q)
    have y := Seven.dot_dvd (X:=(d:ℤ) • (A-D • T (q*m))) u t
    convert y using 1
    simp only [dot,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at h ⊢
    linear_combination (d:ℤ)*D*h
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast s.dp.ne')

#print axioms Screen.discrepancy
#print axioms Screen.pin

end
end Patch

end ThreeCubesResearch.QC
