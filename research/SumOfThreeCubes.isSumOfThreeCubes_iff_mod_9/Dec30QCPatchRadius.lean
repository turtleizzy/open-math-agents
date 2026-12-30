import Dec30QCPatchApprox

/-! In the tested interval a mesh matches every index to within half the target radius. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

theorem Mesh.radius (m : Mesh x Z k c) (z : 2 ≤ Z) (hi : i ≤ Z^95) :
    2*(Z:ℝ)^6 * |i*(k*x-c)| ≤ k := by
  have h : 2*Z^6*i ≤ k*Z^80 := calc
    _ ≤ 2*Z^6*Z^95 := Nat.mul_le_mul_left _ hi
    _ ≤ Z^22*Z^80 := by
      rw [mul_assoc,← pow_add,← pow_add]
      exact payoff (by omega) z (by decide)
    _ ≤ _ := Nat.mul_le_mul_right _ m.low.le
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right
    (show 2*(Z:ℝ)^6*i ≤ k*(Z:ℝ)^80 by exact_mod_cast h) (abs_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) m.fine

theorem Mesh.hit (m : Mesh x Z k c) (z : 2 ≤ Z) (hi : i ≤ Z^95)
    (v : 2*(Z:ℤ)^6 * |i*c - (k:ℤ)*t| ≤ k) :
    Hit x Z i := by
  have kp : 0 < k := (Nat.zero_le _).trans_lt m.low
  have a := m.radius z hi
  have b : 2*(Z:ℝ)^6 * |i*c - (k:ℝ)*t| ≤ k := by exact_mod_cast v
  have e : (k:ℝ)*(i*x-t)=i*(k*x-c)+(i*c-(k:ℝ)*t) := by ring
  have d := abs_add_le (i*((k:ℝ)*x-c)) (i*c-(k:ℝ)*t)
  rw [← e,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at d
  refine ⟨t,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
  linarith only [a,b,mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ 2*Z^6 by positivity)]

theorem Mesh.near (m : Mesh x Z k c) (z : 2 ≤ Z) (hi : i ≤ Z^95)
    (v : Hit x Z i) :
    ∃ t : ℤ, (Z:ℤ)^6 * |i*c - (k:ℤ)*t| ≤ 2*k := by
  obtain ⟨t,h⟩ := v
  refine ⟨t,?_⟩
  have a := m.radius z hi
  have e : (i:ℝ)*c - (k:ℝ)*t=k*(i*x-t)-i*(k*x-c) := by ring
  have d := abs_sub ((k:ℝ)*(i*x-t)) (i*(k*x-c))
  rw [← e,abs_mul (k:ℝ),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)] at d
  have w : (Z:ℝ)^6 * |i*c - (k:ℝ)*t| ≤ 2*k := by
    linarith only [a,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ 2*Z^6 by positivity),Nat.cast_nonneg (α:=ℝ) k]
  exact_mod_cast w

#print axioms Mesh.hit
#print axioms Mesh.near

end
end Patch

end ThreeCubesResearch.QC
