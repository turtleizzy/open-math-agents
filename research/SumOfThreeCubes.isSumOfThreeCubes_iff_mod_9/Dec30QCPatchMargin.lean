import Dec30QCPatchBrief

/-! The scale choices put the amplified observable strictly inside the constancy region. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec}

theorem Frame.margin (a : Frame X R Z) (c : 10*C^2 ≤ X) :
    (18:ℤ)^3*X^13*(8*((↑(X^3:ℕ):ℤ)^2+(10*(C:ℤ)^2)^3)) < Z := by
  have w : 18^3*X^13*(8*((X^3)^2+(10*C^2)^3)) < Z := by
    have t := Nat.pow_le_pow_right a.x (by decide : 3 ≤ 6)
    calc
      _ ≤ 18^3*X^13*(8*(X^6+X^6)) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl
          ((Nat.pow_le_pow_left c 3).trans t)))
      _ = 93312*X^19 := by ring
      _ < X*X^19 := Nat.mul_lt_mul_of_pos_right
        ((show (93312:ℕ) < 100000 by decide).trans_le a.big) (pow_pos a.x _)
      _ = X^20 := by ring
      _ ≤ Z := (Nat.pow_le_pow_right a.x (by decide : 20 ≤ 200)).trans a.xz
  exact_mod_cast w

theorem Lifted.brief (a : Lifted A U v u d C (X^3) G₀ Q Z r g)
    (f : Frame X R Z) (c : 10*C^2 ≤ X) (pg : 0 < G₀) (pq : 0 < Q) :
    Brief X (G₀*g*Q^2) u := by
  let k := (18:ℤ)^3*X^13
  let w := 8*((↑(X^3:ℕ):ℤ)^2+(10*(C:ℤ)^2)^3)
  let q := (↑(G₀*g*Q^2:ℕ):ℤ)
  have zp := f.zpos
  have gp := a.chosen.pg
  have p : 0 < q := by unfold q; positivity
  have h : k*w < Z := f.margin c
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg Z)
  change (Z:ℤ)*(k*sz u^3) < Z*q^2
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left a.short (by unfold k; positivity : 0 ≤ k)).trans_lt
    ((mul_assoc k w (q^2)).ge.trans_lt (mul_lt_mul_of_pos_right h (by positivity)))

theorem Normalized.scale (a : Normalized G₀ Z Y L Q) (b : Range R Q) (l : L ≤ R) :
    G₀ ≤ R^104 := by
  calc
    _ ≤ G₀*Z^100 := Nat.le_mul_of_pos_right _ (pow_pos a.zpos 100)
    _ ≤ L^3*Q := a.lo
    _ ≤ R^3*R^101 := Nat.mul_le_mul (Nat.pow_le_pow_left l 3) b.hi
    _ = _ := (pow_add R 3 101).symm

theorem Frame.aux (f : Frame X R Z) : Z^95 ≤ R :=
  (Nat.pow_le_pow_right f.zpos (by decide : 95 ≤ 100)).trans f.zr

theorem Lifted.veil (a : Lifted A U v u d C Y G₀ Q Z r g)
    (f : Frame X R Z) (b : Range R Q) (w : G₀ ≤ R^104) : G₀*g*Q^2 ≤ R^307 := by
  have gl := (Nat.le_of_dvd a.chosen.pos a.chosen.div).trans (a.chosen.bound.trans f.aux)
  apply (Nat.mul_le_mul (Nat.mul_le_mul w gl) (Nat.pow_le_pow_left b.hi 2)).trans
  rw [← pow_mul,← pow_succ,← pow_add]

#print axioms Lifted.brief
#print axioms Lifted.veil

end
end Patch

end ThreeCubesResearch.QC
