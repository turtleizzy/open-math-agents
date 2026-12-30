import Dec30QCPatchBlocked

/-! The denominator prime is impossible for a reduced center whose first coordinate has maximal height. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

set_option exponentiation.threshold 2500 in
theorem Screen.no_pole (s : Screen n T D A d X R Z)
    (b : Range R Q) (e : ∃ j : ℕ, Q=p^j) (hp : p.Prime) (hd : (p:ℤ) ∣ D)
    (red : Axes.Reduced D A) (a : |A 0|=sz A) : False := by
  have nzA : A ≠ 0 := fun h => s.nn (by
    have z := s.level
    rw [h,show cube 0=0 by simp [cube]] at z
    exact (mul_eq_zero.mp z.symm).resolve_right (pow_ne_zero _ s.dn))
  have nz : A 0 ≠ 0 := abs_pos.mp (a.symm ▸ sz_pos nzA)
  let L := (A 0).natAbs
  have pl : 0 < L := Int.natAbs_pos.mpr nz
  have l : L ≤ R := by
    have k : (L:ℤ) ≤ R := by rw [show (L:ℤ)=sz A by simp [L,a]]; exact s.height
    exact_mod_cast k
  have la : (L:ℤ)=sz A := (Int.natCast_natAbs _).trans a
  have eq : A 0^2=(L:ℤ)^2 := by rw [la,← a,sq_abs]
  let E := d*D.natAbs
  have ep : 0 < E := mul_pos s.dp (Int.natAbs_pos.mpr s.dn)
  obtain ⟨M,sp,big,div⟩ := s.frame.abundant ep s.size
  have pole := s.anchor b (sp.relax (dvd_mul_right _ _)) big hp hd e red nz
  have near (q : ℕ) (pq : 0 < q) (d : Q^2 ∣ q) :=
    (Rotor.see s.row).pass (pow_pos b.pq _) pq (mul_pos sp.pos (pow_pos b.pq _)) d (dvd_mul_left _ _)
  obtain ⟨v,v0⟩ := project pole rfl pl (l.trans (b.above s.frame).le) eq
  have lo : Z^100 ≤ L^3*Q :=
    s.frame.zr.trans ((b.above s.frame).le.trans (Nat.le_mul_of_pos_left _ (pow_pos pl _)))
  have hi : L^3*Q < M := by
    calc
      _ ≤ R^3*R^101 := Nat.mul_le_mul (Nat.pow_le_pow_left l _) b.hi
      _ = R^104 := (pow_add R 3 101).symm
      _ ≤ R^2000 := Nat.pow_le_pow_right s.frame.rpos (by decide)
      _ < M := big
  obtain ⟨G₀,gd,m⟩ := divisor (pow_pos s.frame.x 3) s.frame.zpos pl lo hi div
  have room : E*G₀ ≤ 2^X :=
    (Nat.mul_le_mul s.size (m.scale b l)).trans
      ((pow_succ' R 104).ge.trans s.frame.room)
  have z := (show (4:ℕ) ≤ 100000 by decide).trans (s.frame.big.trans s.frame.xle)
  have x := (show (2:ℕ) ≤ 100000 by decide).trans s.frame.big
  obtain ⟨r,g,u,y⟩ := lifted m v0 la.ge eq z ep s.frame.xz x room
  exact s.blocked b l pole near m (sp.small gd) v0 y

#print axioms Screen.no_pole

end
end Patch

end ThreeCubesResearch.QC
