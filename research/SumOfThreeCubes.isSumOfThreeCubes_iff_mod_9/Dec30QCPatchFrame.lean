import Dec30QCPatchTests

/-! Polynomial test ranges and exponential height allowances used uniformly over the varying rational centers. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

structure Frame (X R Z : ℕ) : Prop where
  big : 100000 ≤ X
  xz : X^200 ≤ Z
  zr : Z^100 ≤ R
  room : R^105 ≤ 2^X

set_option exponentiation.threshold 100000 in
theorem frame {s : ℕ} (b : 100000 ≤ s) :
    Frame (s^4) (2^(s^2)) ((s^4)^200) := by
  have ps : 0 < s := by omega
  have lo : 100000 ≤ s^4 := b.trans (le_self_pow₀ ps (by decide))
  refine ⟨lo,le_rfl,?_,?_⟩
  · rw [← pow_mul,← pow_mul]
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s)).le _).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [sq]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [← pow_mul,show s^4=s^2*s^2 by ring]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ ((show 105 ≤ s by omega).trans (le_self_pow₀ ps (by decide))))

theorem Frame.x (a : Frame X R Z) : 0 < X := by have := a.big;omega
theorem Frame.xle (a : Frame X R Z) : X ≤ Z :=
  (le_self_pow₀ a.x (by decide : (200:ℕ) ≠ 0)).trans a.xz
theorem Frame.zpos (a : Frame X R Z) : 0 < Z := a.x.trans_le a.xle
theorem Frame.zle (a : Frame X R Z) : Z ≤ R :=
  (le_self_pow₀ a.zpos (by decide : (100:ℕ) ≠ 0)).trans a.zr
theorem Frame.xr (a : Frame X R Z) : X ≤ R := a.xle.trans a.zle
theorem Frame.rpos (a : Frame X R Z) : 0 < R := a.x.trans_le a.xr
theorem Frame.rb (a : Frame X R Z) : 100000 ≤ R := a.big.trans a.xr
theorem Frame.rle (a : Frame X R Z) : R ≤ 2^X :=
  (le_self_pow₀ a.rpos (by decide : (105:ℕ) ≠ 0)).trans a.room
theorem Frame.range (a : Frame X R Z) : X^3 ≤ Z^95 :=
  (Nat.pow_le_pow_left a.xle 3).trans (Nat.pow_le_pow_right a.zpos (by decide))

theorem Frame.lcm (a : Frame X R Z) :
    (X^3+1)*(R^2000*(X^3)^X) < 2^(X^3) := by
  have x := a.x
  have m : X^3+1 ≤ 2^(3*X+1) := by
    rw [pow_add,pow_one,mul_comm 3, pow_mul]
    have e := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=X)).le 3
    have p := pow_pos x 3
    omega
  calc
    _ ≤ 2^(3*X+1)*((2^X)^2000*((2^X)^3)^X) := by
      have r := a.rle
      have b := (Nat.lt_two_pow_self (n:=X)).le
      gcongr
    _ = 2^(3*X+1+(X*2000+X*3*X)) := by
      rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,mul_assoc X 3 X]
    _ < _ := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mpr
      have e := Nat.mul_le_mul_right (X^2) a.big
      have w : X ≤ X^2 := le_self_pow₀ x (by decide)
      nlinarith only [x,e,w]

#print axioms frame
#print axioms Frame.lcm

end
end Patch

end ThreeCubesResearch.QC
