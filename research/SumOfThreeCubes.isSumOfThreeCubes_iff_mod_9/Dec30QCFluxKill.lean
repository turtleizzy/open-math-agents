import Dec30QCFluxRanges

/-! Small integral evaluations at a small rational point force exact vanishing at the origin. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

theorem mass_drop (P : Poly) : mass 1 P.divX ≤ mass 1 P := by
  let b := P.divX.natDegree+P.natDegree+1
  rw [mass_range 1 (show P.divX.natDegree < b by unfold b; omega),
    mass_range 1 (show P.natDegree < b+1 by unfold b; omega)]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [coeff_divX,one_pow,mul_one]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem Huge.tiny (s : Huge N k) (hz : k*|z| ≤ N) : |z| ≤ 1 :=
  le_of_mul_le_mul_left (by
    rw [mul_one]
    exact hz.trans (by simpa using (s.low (show 1≤100000000 by decide)).le)) s.pos

theorem Huge.constant (s : Huge N k) (hz : k*|z| ≤ N)
    (hi : Whole P) (hm : mass 1 P ≤ N^34000000)
    (hv : k*|P.eval z| ≤ N^34000000) : P.coeff 0=0 := by
  by_contra hn
  have h := mul_le_mul_of_nonneg_left (int_abs (hi 0) hn) s.pos.le
  rw [mul_one] at h
  have e : P.coeff 0=P.eval z-z*P.divX.eval z := by
    have r := congrArg (Polynomial.eval z) (divX_mul_X_add P)
    rw [eval_add,eval_mul,eval_X,eval_C] at r
    linarith
  have h₁ := (eval_mass zero_le_one (s.tiny hz) P.divX).trans ((mass_drop P).trans hm)
  have h₂ := mul_le_mul hz h₁ (abs_nonneg _) (zero_le_one.trans s.base.le)
  have h₃ := mul_le_mul_of_nonneg_left (abs_sub (P.eval z) (z*P.divX.eval z)) s.pos.le
  rw [e] at h
  rw [abs_mul] at h₃
  have h₄ := s.low (show 34000000+2 ≤ 100000000 by decide)
  rw [pow_add] at h₄
  have h₅ : 0 ≤ N^34000000 := pow_nonneg (zero_le_one.trans s.base.le) _
  have h₆ := mul_le_mul_of_nonneg_right (show 1+N≤N^2 by nlinarith [s.big]) h₅
  linarith only [h,h₂,h₃,h₄,h₆,hv]

theorem Huge.kill (s : Huge N k) (hz : k*|z| ≤ N) (hz' : 1 ≤ k*|z|)
    (hi : Whole P) (hm : mass 1 P ≤ N^34000000)
    (hv : k^d*|P.eval z| ≤ N^34000000) : X^d ∣ P := by
  induction d generalizing P with
  | zero => simp
  | succ d ih =>
    have h₁ : P.coeff 0=0 := s.constant hz hi hm
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ s.one.le (Nat.succ_ne_zero d))
        (abs_nonneg _)).trans hv)
    have he := divX_mul_X_add P
    rw [h₁,map_zero,add_zero] at he
    have h₂ : Whole P.divX := fun i => by rw [coeff_divX]; exact hi _
    have h₃ : k^d*|P.divX.eval z| ≤ N^34000000 := by
      conv_lhs at hv => rw [← he,eval_mul,eval_X,abs_mul,pow_succ]
      apply le_trans (le_mul_of_one_le_right
        (mul_nonneg (pow_nonneg s.pos.le _) (abs_nonneg _)) hz')
      exact le_trans (le_of_eq (by ring)) hv
    rw [pow_succ,← he]
    exact mul_dvd_mul (ih h₂ ((mass_drop P).trans hm) h₃) dvd_rfl

#print axioms mass_drop
#print axioms Huge.constant
#print axioms Huge.kill


end
end Flux

end ThreeCubesResearch.QC
