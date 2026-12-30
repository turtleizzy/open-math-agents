import Dec30HAPortTests

/-! A uniform test at every sufficiently high square power of a pole prime. The ambient representatives can vary freely. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Port

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}


theorem Center.separate (h : Center n D A M p l T) (qp : 0 < Q) {f : Vec →ₗ[ℤ] ℤ}
    (e : Projected D A (T (Q*Q)) Q (cost A l) f) (gp : 0 < g) (co : M.Coprime g)
    (u : Hit n T (g*(Q*Q)) X) (v : Hit n T (g*(Q*Q)) Y)
    (j : f (offset D A X) ≠ f (offset D A Y)) :
    (min g Q:ℕ)*((g*(Q*Q):ℕ):ℤ) ≤ fee D A l*(sz X+sz Y) := by
  have bp := Nat.mul_pos qp qp
  obtain ⟨t,b⟩ := h.classes gp co bp u
  obtain ⟨V,_,w,r⟩ := hit_displacement (Nat.mul_pos gp bp) u v (by rintro rfl;exact j rfl)
  rw [Nat.cast_mul g] at r
  have m : ((min g Q:ℕ):ℤ) ≤ cost A l*sz V := by
    rw [Nat.cast_min]
    by_cases z : polar V A = 0
    · have c : ((Q*Q:ℕ):ℤ) ∣ 3*polar V X := (dvd_mul_left ..).trans r
      have d := (polar_mod (A:=V) (B:=V) (fun _ => Int.ModEq.refl _) b).mul_left 3
      exact (min_le_right ..).trans (e.gap V z (d.dvd_iff.mp c) (lin_gap j w))
    have a := polar_transfer t ((dvd_mul_right ..).trans r)
    exact (min_le_left ..).trans
      ((Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) z)) ((dvd_abs ..).mpr a)).trans
        ((polar_size A V).trans (mul_le_mul_of_nonneg_right (cost_ge A l).2.1 (sz_nonneg _))))
  have z : ((g*(Q*Q):ℕ):ℤ)*sz V ≤ sz X+sz Y := by
    rw [←abs_of_nonneg (Int.natCast_nonneg (g*(Q*Q))),←sc_sz,w,add_comm]
    exact sub_sz _ _
  apply (mul_le_mul_of_nonneg_right m (Int.natCast_nonneg _)).trans
  rw [mul_assoc,mul_comm (sz V)]
  exact mul_le_mul (cost_le_fee ..) z (mul_nonneg (by positivity) (sz_nonneg _)) (fee_pos ..).le

theorem Center.test (h : Center n D A M p l T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (pr : p.Prime) (b : Q=p^k) (large : fee D A l < (Q:ℤ)) :
    ∃ F, Test n (fee D A l) M Q T F := by
  have qp := b ▸ Nat.pow_pos pr.pos (n:=k)
  have bp : 0 < Q*Q := Nat.mul_pos qp qp
  have a := (dvd_pow_self ((Q*Q:ℕ):ℤ) (by decide : 2≠0)).trans
    (h.row.precise _ bp)
  have u : IsCoprime ((Q*Q:ℕ):ℤ) (A l) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,b]
    have t := pr.coprime_iff_not_dvd.mpr (show ¬p ∣ (A l).natAbs from
      fun v => h.unit (Int.natCast_dvd.mpr v))
    exact (t.pow_left k).mul_left (t.pow_left k)
  have d : ((Q*Q:ℕ):ℤ) ∣ D^(k+k) := by
    rw [b,Nat.cast_mul,Nat.cast_pow,pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd h.pole _) (pow_dvd_pow_of_dvd h.pole _)
  obtain ⟨f,e⟩ := projected nc h.nz h.level a u d ((cost_le_fee ..).trans_lt large)
  exact ⟨fun X => f (offset D A X),fun _ gp co _ v => h.evaluate qp e gp co v,
    fun _ gp co _ _ u v j => h.separate qp e gp co u v j⟩

theorem Test.weaken {F : Vec → ℤ} (t : Test n D M Q T F) (c : D ≤ C) : Test n C M Q T F := by
  constructor
  · intro g gp co X u
    obtain ⟨j,d,z⟩ := t.tag g gp co X u
    exact ⟨j,d,z.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right c (by positivity)) (by have := sz_nonneg X;omega))⟩
  intro g gp co X Y u v ne
  exact (t.gap g gp co X Y u v ne).trans
    (mul_le_mul_of_nonneg_right c (add_nonneg (sz_nonneg X) (sz_nonneg Y)))

#print axioms Center.test


end Port

end
end ThreeCubesResearch.HA
