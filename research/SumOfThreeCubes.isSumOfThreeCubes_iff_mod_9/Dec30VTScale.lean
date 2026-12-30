import Dec30VTTwo

/-! The slope bound in terms of the fourth coordinate of the toric row. -/
namespace ThreeCubesResearch.VT.Solo

open WT NX.Toric

set_option maxHeartbeats 1900000

variable {a b c d n u v : ℤ}

theorem sides (q : Row n a b c d) (l : d≠0)
    (u₀ : u≠0) (v₀ : v≠0) (s : d*v=u*c) :
    max a.natAbs b.natAbs ≤ (n.natAbs+u.natAbs+v.natAbs)*d.natAbs := by
  obtain ⟨_,_,z⟩ := q.nz l
  have a₀ := Int.natAbs_pos.mpr l
  have a₁ := Int.natAbs_pos.mpr v₀
  have a₂ := Int.natAbs_pos.mpr u₀
  have y : a*b*v=u*d^2 := by
    apply mul_right_cancel₀ z
    linear_combination v*q.cube+d^2*s
  have h := congrArg Int.natAbs y
  simp only [Int.natAbs_mul,Int.natAbs_pow] at h
  have m : min a.natAbs b.natAbs ≤ u.natAbs*d.natAbs := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    calc
      _ ≤ a.natAbs*b.natAbs := by rw [pow_two];gcongr <;> omega
      _ ≤ a.natAbs*b.natAbs*v.natAbs := Nat.le_mul_of_pos_right _ a₁
      _ = u.natAbs*d.natAbs^2 := h
      _ ≤ _ := by rw [mul_pow];gcongr;exact Nat.le_self_pow (by decide) _
  have b₁ : c.natAbs ≤ v.natAbs*d.natAbs := by
    have g := congrArg Int.natAbs s
    simp only [Int.natAbs_mul] at g
    exact (Nat.le_mul_of_pos_left _ a₂).trans_eq (g.symm.trans (mul_comm _ _))
  have t₁ : a.natAbs≤n.natAbs+c.natAbs+b.natAbs := by
    have f : n-c-b=a := by linear_combination -q.level
    have k := Int.natAbs_sub_le (n-c) b
    rw [f] at k
    exact k.trans (Nat.add_le_add_right (Int.natAbs_sub_le n c) _)
  have t₂ : b.natAbs≤n.natAbs+c.natAbs+a.natAbs := by
    have f : n-c-a=b := by linear_combination -q.level
    have k := Int.natAbs_sub_le (n-c) a
    rw [f] at k
    exact k.trans (Nat.add_le_add_right (Int.natAbs_sub_le n c) _)
  rw [add_mul,add_mul]
  have g := Nat.le_mul_of_pos_right n.natAbs a₀
  omega

def factor (n u v : ℤ) := (u*v).natAbs*(n.natAbs+u.natAbs+v.natAbs)

theorem linear (q : Mixed n a b c d) (u₀ : u≠0) (v₀ : v≠0) (s : d*v=u*c) :
    (max (volume a) (volume b))^2 ≤ factor n u v*d.natAbs := by
  have z := (q.row.nz q.dn).2.2
  have w : v^3*a*b=u^3*c^2 := by
    apply mul_right_cancel₀ z
    rw [show v^3*a*b*c=v^3*(a*b*c) by ring,q.row.cube,←mul_pow,mul_comm v,s]
    ring
  rw [factor,mul_assoc]
  exact (Slope.square q w u₀ v₀).trans (Nat.mul_le_mul_left _ (sides q.row q.dn u₀ v₀ s))

#print axioms sides
#print axioms linear

end ThreeCubesResearch.VT.Solo
