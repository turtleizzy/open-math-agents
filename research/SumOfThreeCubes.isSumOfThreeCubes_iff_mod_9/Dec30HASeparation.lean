import Dec30HALocal

/-! Minimal separation of distinct representatives in one anchor row. The estimate applies at every positive modulus. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y V W U : Vec} {t : ℤ}

theorem Anchor.separation (x : Anchor n) :
    ∃ E : ℤ, 0 < E ∧ ∀ {q g B : ℕ} {X Y : Vec},
      Cut x.D q g B → Hit n x.points q X → Hit n x.points q Y → X ≠ Y →
      (min (g^2) B:ℕ)*(q:ℤ)^2 ≤ E*(sz X + sz Y)^2 := by
  obtain ⟨C,c,u⟩ := tangent_lower x.good
  refine ⟨C+(9*sz x.A^2)^2,by positivity,?_⟩
  intro q g B X Y s a b ne
  have hq : 0 < q := s.eq ▸ Nat.mul_pos s.gp s.bp
  obtain ⟨V,nv,f,r⟩ := hit_displacement hq a b ne
  obtain ⟨t,z,d,k⟩ := x.classes s a
  have v := sz_pos nv
  have w : ((min (g^2) B:ℕ):ℤ) ≤ (C+(9*sz x.A^2)^2)*sz V^2 := by
    rw [add_mul]
    push_cast
    by_cases l : polar V x.A = 0
    · have a := polar_transfer k.bad (show (B:ℤ) ∣ 3*polar V X by
        rw [←s.int_eq] at r;exact (dvd_mul_left _ _).trans r)
      exact (min_le_right ..).trans ((u s z d nv l ((s.bcop x.good.three).dvd_of_dvd_mul_left a)).trans
        (le_add_of_nonneg_right (by positivity)))
    have a := polar_transfer k.good (show (g:ℤ) ∣ 3*polar V X by
      rw [←s.int_eq] at r;exact (dvd_mul_right _ _).trans r)
    apply (min_le_left ..).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) l)) ((dvd_abs _ _).mpr a)).trans
        (polar_size _ _)) _
  have h : (q:ℤ)*sz V ≤ sz X+sz Y := by
    rw [← abs_of_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℤ)),←sc_sz,f,add_comm]
    exact sub_sz _ _
  calc
    _ ≤ (C+(9*sz x.A^2)^2)*sz V^2*(q:ℤ)^2 := mul_le_mul_of_nonneg_right w (by positivity)
    _ = (C+(9*sz x.A^2)^2)*((q:ℤ)*sz V)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)

#print axioms Anchor.separation

end
end ThreeCubesResearch.HA
