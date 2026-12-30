import Dec30QCSurgePrime

/-! The recovered tangency conflicts with the finite integrality test and the rank bound. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem gap_pair (e : Frame n T S d b k h r W) (b0 : Start n T S k b) :
    Clear T S k b ∨ Clear T S k (b^2) := by
  by_contra! bad
  obtain ⟨q,V,x⟩ := trial bad.1
  obtain ⟨g,U,y⟩ := trial bad.2
  obtain ⟨p,a,z,top⟩ := route e b0 x y
  have l := e.initial
  have t := e.small
  have m := e.ready.pos
  have w := e.last.test
  have sm : (2:ℤ)^(d+h) < r := by
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      (by omega : d+h < k*b+100*b)).trans_le e.low
  have cf := (e.laws.basic _ _ _ w.support w.nz w.line w.box sm).leading
    (vanishing _ V) (independent e x)
  have A := b0.upper w e.low e.left (by omega) (by omega)
  have B := b0.upper x.obs x.low (x.wave e.ready) (by omega) (by omega)
  have K := ceil_low e.ready.active k b
  unfold limit at K
  exact b0.scope.no_touch A B ((w.box.cross x.obs.box).mono (by omega)) cf (z.tangent top)

#print axioms gap_pair
end
end Surge

end ThreeCubesResearch.QC
