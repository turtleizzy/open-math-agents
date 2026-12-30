import Dec30QCApproachTransfer
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! The homogeneous pole identity and the spacing of a simple real branch. -/
namespace ThreeCubesResearch.QC

namespace Center.Seed

variable {n p b c d t v : ℤ}

set_option maxHeartbeats 470000

theorem pole (hi : Seed n p b c d t v) :
    9*c^2*p^3*det3 n p b c d t v =
      (4*b^3+5*n*c^3)*p^6-d^3*(4*b^6+10*n*b^3*c^3+13*n^2*c^6)*p^3+
      d^6*(b^3-n*c^3)^3 := by
  have he := hi.det_expand
  unfold tailJ at he
  linear_combination p^3*he+
    (d^6*((p*v)^2+(p*v)*(b^3-n*c^3)+(b^3-n*c^3)^2)-
      4*d^3*p^3*(p*v+b^3-n*c^3)-18*d^3*p^3*n*c^3)*hi.input

end Center.Seed

namespace Approach

open Center

noncomputable def delta (n z g : ℝ) : ℝ :=
  (4*z^3+5*n)*g^6-(4*z^6+10*n*z^3+13*n^2)*g^3+(z^3-n)^3

noncomputable def slope (n z g r : ℝ) : ℝ :=
  (g^2+g*r+r^2)*((4*z^3+5*n)*(g^3+r^3)-(4*z^6+10*n*z^3+13*n^2))

set_option maxHeartbeats 640000

theorem normalized {n p b c d t v : ℤ} (hi : Seed n p b c d t v) :
    delta n ((b:ℝ)/c) ((p:ℝ)/(d*c)) =
      9*((p:ℝ)/(d*c))^3*det3 n p b c d t v/((d:ℝ)^3*(c:ℝ)^4) := by
  have hc : (c:ℝ) ≠ 0 := by exact_mod_cast hi.cp.ne'
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast hi.dp.ne'
  have he := congrArg (fun x : ℤ => (x:ℝ)) hi.pole
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_sub,Int.cast_ofNat] at he
  unfold delta
  field_simp
  linear_combination -he

theorem discriminant (n z : ℝ) :
    (4*z^6+10*n*z^3+13*n^2)^2-4*(4*z^3+5*n)*(z^3-n)^3 =
      27*n*(4*z^9+8*n*z^6+8*n^2*z^3+7*n^3) := by ring

theorem spacing {n z g r H : ℝ} (hr : delta n z r=0) (hh : 0<H)
    (he : 2*H*|delta n z g| < |slope n z g r|) :
    2*|H*g-H*r| < 1 := by
  have hf : delta n z g=(g-r)*slope n z g r := by
    unfold delta slope at *
    linear_combination hr
  rw [hf,abs_mul,← mul_assoc] at he
  have hs : 0 < |slope n z g r| := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh.le) (abs_nonneg _))
      (abs_nonneg _)) he
  rw [← mul_sub,abs_mul,abs_of_pos hh,← mul_assoc]
  exact lt_of_mul_lt_mul_right (by simpa using he : _ < 1*|slope n z g r|) hs.le

#print axioms Center.Seed.pole
#print axioms normalized
#print axioms discriminant
#print axioms spacing

end Approach

end ThreeCubesResearch.QC
