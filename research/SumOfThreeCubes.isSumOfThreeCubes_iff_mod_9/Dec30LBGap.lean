import Dec30LBFrame

/-! A controlled first minimum bounds the index of the auxiliary frame. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

theorem Watch.short (h : Watch P M s r N D q W) (sc : 1 < s) :
    tight D q W := by
  have a := h.small
  have rp : 0 < r := by by_contra! z; simp [factor,Nat.eq_zero_of_le_zero z] at a
  have w : (D:ℤ) ≤ 27*D*(s:ℤ)^2 := by
    rw [mul_right_comm (27:ℤ)]
    exact le_mul_of_one_le_left (by positivity) (show 1 ≤ 27*(s:ℤ)^2 by
      have := one_le_pow₀ (by omega : 1 ≤ (s:ℤ)) (n:=2)
      linarith)
  unfold factor at a
  push_cast at a
  unfold tight
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg r)
  linarith [mul_le_mul_of_nonneg_right w (mul_nonneg (Int.natCast_nonneg r)
    (pow_nonneg (sz_nonneg W) 3))]

theorem Watch.gap (h : Watch P M s r N D q W) (sc : 1 < s) (no : ¬ Two P D q)
    (V) (v : along P q V) (nz : V ≠ 0) : (q:ℤ)^2 ≤ (factor D s r:ℤ)*sz V^3 := by
  by_cases z : cross V W = 0
  · exact h.paid.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sz_nonneg _) (h.least V v nz z) _) (by positivity))
  have n : ¬ tight D q V := fun x => no ⟨V,W,v,h.here,x,h.short sc,z⟩
  have rp : 0 < r := by
    by_contra! y;have := h.small;simp [factor,Nat.eq_zero_of_le_zero y] at this
  have l : D ≤ factor D s r := by
    have sp : 0 < s := by omega
    exact ((show D ≤ 27*D by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos sp 2))).trans
      (Nat.le_mul_of_pos_right _ rp)
  exact (le_of_not_gt n).trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr l)
    (pow_nonneg (sz_nonneg V) _))

theorem index_bound (h : 0 < q) (e : det W U V = (q:ℤ)^2*c)
    (w : sz W^3 ≤ (C:ℤ)*q^2) (u : sz U^3 ≤ (C:ℤ)*q^2) (v : sz V^3 ≤ (C:ℤ)*q^2) :
    c.natAbs ≤ 6*C := by
  have t := det_sz W U V
  rw [e,abs_mul,abs_of_nonneg (sq_nonneg _)] at t
  have bw := sz_nonneg W
  have bu := sz_nonneg U
  have bv := sz_nonneg V
  have r := mul_le_mul (mul_le_mul w u (by positivity) (by positivity)) v
    (by positivity) (by positivity)
  apply (Int.ofNat_le).mp
  rw [Int.natCast_natAbs,Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℤ)^2 by positivity)
  apply t.trans
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  push_cast
  linarith

#print axioms Watch.gap
#print axioms index_bound

end
end ThreeCubesResearch.LB
