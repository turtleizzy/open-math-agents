import Dec30QCPatchScreen
import Dec29BlockEliminate

/-! The finite precision forces the exact cubic level of the center and bounds its elimination coefficients. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

theorem Frame.ir (a : Frame X R Z) : (100000:ℤ) ≤ R := by exact_mod_cast a.rb
theorem Frame.one (a : Frame X R Z) : (1:ℤ) ≤ R := by exact_mod_cast a.rpos

theorem Screen.grad (s : Screen n T D A d X R Z) : sz (Grad A) ≤ (R:ℤ)^2 := by
  apply FX.Mesh.bound
  intro i
  rw [Grad,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((coord _ _).trans s.height) _

theorem Screen.cube_bound (s : Screen n T D A d X R Z) : |cube A| ≤ (R:ℤ)^4 := by
  rw [show cube A=dot A (Grad A) by simp [cube,dot,Grad]; ring]
  apply (Seven.dot_le _ _).trans
  rw [show (R:ℤ)^4=(R:ℤ)*R*R^2 by ring]
  have h : (3:ℤ) ≤ R := (show (3:ℤ) ≤ 100000 by decide).trans s.frame.ir
  have := sz_nonneg (Grad A)
  have := sz_nonneg A
  have u := s.height
  have v := s.grad
  gcongr

theorem Screen.level (s : Screen n T D A d X R Z) : cube A=n*D^3 := by
  obtain ⟨M,sp,b,_⟩ := s.frame.abundant s.dp s.dle
  have z := s.frame.zpos
  have u := s.tests.cover s.row (pow_pos z _) sp sp.pos (dvd_refl M)
  have c := MeshSharp.cube_congr (X:=A) (Y:=D • T M) u
  rw [MeshSharp.cube_scale] at c
  have v := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (s.row.precise M sp.pos)
  have e : (M:ℤ) ∣ cube A-n*D^3 := by
    convert dvd_add c (dvd_mul_of_dvd_right v (D^3)) using 1 <;> try rfl
    ring
  apply sub_eq_zero.mp
  apply MeshSharp.zero_of_small_dvd e
  have nr : |n*D^3| ≤ (R:ℤ)^4 := by
    rw [abs_mul,abs_pow,pow_succ' _ 3]
    exact mul_le_mul s.nle (pow_le_pow_left₀ (abs_nonneg _) s.Dle 3) (by positivity) (by positivity)
  calc
    _ ≤ (R:ℤ)^4+R^4 := (abs_sub _ _).trans (add_le_add s.cube_bound nr)
    _ ≤ (R:ℤ)^5 := by
      rw [← two_mul,pow_succ' _ 4]
      exact mul_le_mul_of_nonneg_right ((show (2:ℤ) ≤ 100000 by decide).trans s.frame.ir)
        (by positivity)
    _ ≤ (R:ℤ)^2000 := pow_le_pow_right₀ s.frame.one (by decide)
    _ < M := by exact_mod_cast b

theorem Screen.coeff (s : Screen n T D A d X R Z) (i : Fin 3) :
    |Block.coeff A i| ≤ (R:ℤ)^14 := by
  have u (j : Fin 3) : |cube A-A j^3| ≤ (R:ℤ)^5 := by
    have r := (pow_le_pow_left₀ (abs_nonneg _) ((coord A j).trans s.height) 3).trans
      (pow_le_pow_right₀ s.frame.one (by decide : 3 ≤ 4))
    rw [← abs_pow] at r
    apply ((abs_sub _ _).trans (add_le_add s.cube_bound r)).trans
    rw [← two_mul,pow_succ' _ 4]
    exact mul_le_mul_of_nonneg_right ((show (2:ℤ) ≤ 100000 by decide).trans s.frame.ir)
      (by positivity)
  rw [Block.coeff,abs_mul,abs_mul,show (R:ℤ)^14=R^4*R^5*R^5 by ring]
  exact mul_le_mul (mul_le_mul s.cube_bound (u _) (abs_nonneg _) (by positivity))
    (u _) (abs_nonneg _) (by positivity)

#print axioms Screen.level
#print axioms Screen.coeff

end
end Patch

end ThreeCubesResearch.QC
