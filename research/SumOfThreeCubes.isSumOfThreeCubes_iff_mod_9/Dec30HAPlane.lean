import Dec30HAPoleGrid
import Dec29StrideLinear
import Dec29StridePolar

/-! A nonzero vector in the intersection of the two tangent lattices has size at least a constant times the square root of the pole modulus. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y V W U : Vec} {t : ℤ}

theorem axis_unit (h : Good n D A) (z : D ∣ t - 1) :
    IsCoprime D (polar (axis n D A) (point n D A t)) := by
  have m : polar (axis n D A) (point n D A 1) ≡
      polar (axis n D A) (point n D A t) [ZMOD D] :=
    (gradient_int (δ:=disc D) _).stable (Int.modEq_iff_dvd.mpr z)
  obtain ⟨k,v⟩ := ((h.first (t:=1) (by decide)).symm.trans m).dvd
  rw [sub_eq_iff_eq_add'.mp v,show (9:ℤ) = 3^2 by decide]
  exact ((h.three.pow_right.mul_right (h.units 0).pow_right).mul_right
    h.mass_unit.pow_right).add_mul_left_right k

theorem tangent_det (nz : A 0 ≠ 0) (l : polar V A = 0)
    (r : polar W A = 0) (u : polar U A = 0) : det V W U = 0 := by
  have h : det V W U * A 0^2 =
      cross W U 0*polar V A+cross U V 0*polar W A+cross V W 0*polar U A := by
    simp [det,dot,cross,polar]
    ring
  rw [l,r,u,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 nz)

theorem tangent_minor (h : Good n D A) (s : Cut D q g B) (z : D ∣ t-1)
    (l : polar V A = 0) (r : polar W A = 0)
    (x : (B:ℤ) ∣ polar V (point n D A t)) (y : (B:ℤ) ∣ polar W (point n D A t))
    (e : cross V W ≠ 0) : (B:ℤ) ≤ 2*sz V*sz W := by
  obtain ⟨i,nz⟩ := exists_coord e
  apply le_trans _ ((coord _ i).trans (cross_sz V W))
  apply Int.le_of_dvd (abs_pos.mpr nz)
  apply (dvd_abs _ _).mpr
  apply (s.bcop (axis_unit h z)).dvd_of_dvd_mul_right
  rw [det_polar (tangent_det (h.nz 0) l r h.pair.left)]
  exact dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _)

theorem transverse (s : Pair A X Y) (e : V ≠ 0) : cross V X ≠ 0 ∨ cross V Y ≠ 0 := by
  by_contra! c
  exact s.independent (parallel_trans (swap_zero c.1) (swap_zero c.2) e)

theorem tangent_lower (h : Good n D A) :
    ∃ E : ℤ, 0 < E ∧ ∀ {q g B : ℕ} {t : ℤ} {V : Vec},
      Cut D q g B → D ∣ t-1 → (B:ℤ) ∣ t^2-disc D →
      V ≠ 0 → polar V A = 0 → (B:ℤ) ∣ polar V (point n D A t) →
      (B:ℤ) ≤ E*sz V^2 := by
  obtain ⟨C,c,u⟩ := h.bounded
  refine ⟨(2*C)^2,by positivity,?_⟩
  intro q g B t V s z d e l x
  obtain ⟨X,Y,r,a,b,p,w⟩ := u _ t s.bp d
  have v := sz_pos e
  have m : (B:ℤ) ≤ 2*sz V*(C*B.sqrt) := by
    rcases transverse r e with k | k
    · exact (tangent_minor h s z l r.left x p k).trans
        (mul_le_mul_of_nonneg_left (FX.Mesh.bound a) (by positivity))
    exact (tangent_minor h s z l r.right x w k).trans
      (mul_le_mul_of_nonneg_left (FX.Mesh.bound b) (by positivity))
  have bpos : 0 < (B:ℤ) := by exact_mod_cast s.bp
  apply le_of_mul_le_mul_right _ bpos
  calc
    _ = (B:ℤ)^2 := (pow_two _).symm
    _ ≤ (2*sz V*(C*B.sqrt))^2 := pow_le_pow_left₀ bpos.le m _
    _ = (2*C)^2*sz V^2*(B.sqrt:ℤ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sqrt_le' B) (by positivity)

#print axioms tangent_minor
#print axioms tangent_lower

end
end ThreeCubesResearch.HA
