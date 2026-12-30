import Dec30QCPatchLevel
import Dec30QCRotorSurface

/-! Uniform growth estimates for the displacement and its contact with the tangent plane. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

theorem Screen.stretch (s : Screen n T D A d X R Z) (hq : R < q) :
    sz (A-D • T q)^3 ≤ (R:ℤ)^5*q^4 := by
  have qp : (1:ℤ) ≤ q := by exact_mod_cast (show 0 < q by omega)
  have t := split_cube (sz_nonneg _) (sz_nonneg _) (sz_nonneg _) (sub_sz A (D • T q))
  rw [sc_sz,mul_pow] at t
  have f : sz A^3 ≤ (R:ℤ)^4*q^4 :=
    ((pow_le_pow_left₀ (sz_nonneg _) s.height 3).trans
      (pow_le_pow_right₀ s.frame.one (by decide : 3 ≤ 4))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ qp))
  have g : |D|^3*sz (T q)^3 ≤ (R:ℤ)^4*q^4 := by
    have w : sz (T q)^3 ≤ (R:ℤ)*q^4 := (s.growth q hq).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast s.frame.xr) (by positivity))
    rw [pow_succ _ 3,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) s.Dle 3) w
      (pow_nonneg (sz_nonneg _) _) (by positivity)
  apply (t.trans (mul_le_mul_of_nonneg_left (add_le_add f g) (by decide : (0:ℤ) ≤ 8))).trans
  have e : (16:ℤ) ≤ R := (show (16:ℤ) ≤ 100000 by decide).trans s.frame.ir
  exact (show (8:ℤ)*(R^4*q^4+R^4*q^4)=16*(R^4*q^4) by ring).le.trans
    ((mul_le_mul_of_nonneg_right e (show (0:ℤ) ≤ R^4*q^4 by positivity)).trans_eq (by ring))

theorem Screen.tangent (s : Screen n T D A d X R Z) (hq : R < q) :
    |Rotor.Plane D A (T q)|^3 ≤ (R:ℤ)^12*q^4 := by
  have w := pow_le_pow_left₀ (abs_nonneg _) (Rotor.plane_bound D A (T q)) 3
  have u : (9:ℤ)^3 ≤ R := (show (9:ℤ)^3 ≤ 100000 by decide).trans s.frame.ir
  rw [mul_pow,mul_pow] at w
  apply w.trans
  rw [show (R:ℤ)^12*q^4=R*(R^2)^3*(R^5*q^4) by ring]
  exact mul_le_mul (mul_le_mul u (pow_le_pow_left₀ (sz_nonneg _) s.grad 3)
    (pow_nonneg (sz_nonneg _) _) (by positivity)) (s.stretch hq)
      (pow_nonneg (sz_nonneg _) _) (by positivity)

structure Range (R Q : ℕ) : Prop where
  lo : R^100 < Q
  hi : Q ≤ R^101

theorem Screen.range (s : Screen n T D A d X R Z) (hp : p.Prime) (hd : (p:ℤ) ∣ D) :
    ∃ j : ℕ, Range R (p^j) := by
  have v : p ≤ R := (Nat.le_of_dvd (Int.natAbs_pos.mpr s.dn)
    (Int.natCast_dvd.mp hd)).trans (by
      have w := s.Dle
      rw [← Int.natCast_natAbs] at w
      exact_mod_cast w)
  obtain ⟨j,j0,j1⟩ := exists_nat_pow_near (pow_pos s.frame.rpos 100 : (1:ℕ) ≤ R^100) hp.one_lt
  exact ⟨j+1,j1,by rw [pow_succ,pow_succ _ 100];exact Nat.mul_le_mul j0 v⟩

#print axioms Screen.tangent
#print axioms Screen.range

end
end Patch

end ThreeCubesResearch.QC
