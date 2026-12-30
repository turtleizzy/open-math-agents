import Dec30QCPatchFrame
import Dec29FXPlaneLines

/-! A row with a rational approximation passing the finite tests, and its supply of matched divisors. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

theorem Frame.force (a : Frame X R Z) (h : ∀ m : ℕ, 0 < m → m ≤ X^3 → (m:ℤ) ∣ z)
    (b : |z| ≤ (R:ℤ)^2000) : z=0 := by
  apply FX.Plane.force_zero h
  apply lt_of_le_of_lt _ a.lcm
  have bz : z.natAbs ≤ R^2000 := by
    rw [← Int.natCast_natAbs] at b
    exact_mod_cast b
  exact Nat.mul_le_mul_left _ (bz.trans (Nat.le_mul_of_pos_right _ (by
    have := a.x; positivity)))

theorem Frame.abundant (a : Frame X R Z) (hd : 0 < d) (sd : d ≤ R) :
    ∃ M, Supply d (Z^95) M ∧ R^2000 < M ∧ M ∣ Nat.lcmUpto (X^3) := by
  have x := a.x
  refine ⟨_,supply hd a.range,?_,free_dvd _ _⟩
  by_contra! s
  exact (a.lcm.trans_le (capacity hd (sd.trans a.rle) (by positivity))).not_ge
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ s))

structure Screen (n : ℤ) (T : ℕ → Vec) (D : ℤ) (A : Vec) (d X R Z : ℕ) : Prop where
  frame : Frame X R Z
  row : Row n T
  growth : ∀ q : ℕ, R < q → sz (T q)^3 ≤ (X:ℤ)*q^4
  tests : Tests T D A d (Z^95)
  height : sz A ≤ R
  size : d * D.natAbs ≤ R
  cost : 10*n.natAbs^2 ≤ X
  dp : 0 < d
  dn : D ≠ 0
  nc : ∀ z : ℤ, z^3 ≠ n

theorem Screen.nn (s : Screen n T D A d X R Z) : n ≠ 0 := by
  simpa [eq_comm] using s.nc 0

theorem Screen.dle (s : Screen n T D A d X R Z) : d ≤ R :=
  (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr s.dn)).trans s.size

theorem Screen.Dle (s : Screen n T D A d X R Z) : |D| ≤ R := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Nat.le_mul_of_pos_left _ s.dp).trans s.size

theorem Screen.nle (s : Screen n T D A d X R Z) : |n| ≤ R := by
  rw [← Int.natCast_natAbs]
  have e : n.natAbs ≤ n.natAbs^2 :=
    le_self_pow₀ (Int.natAbs_pos.mpr s.nn) (by decide)
  exact_mod_cast e.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans
    (s.cost.trans s.frame.xr))

#print axioms Frame.force
#print axioms Frame.abundant
#print axioms Screen.nle

end
end Patch

end ThreeCubesResearch.QC
