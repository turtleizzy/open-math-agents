import Dec30QCBandContent

/-! Separated moduli cannot give two parallel short observations under the pointwise cubic estimate. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem same (row : Row n T) (nn : n ≠ 0) (g : Cubic T S K)
    (h : Supported S r) (y : Seven.parallel r V (T r)) (uz : U ≠ 0) (vz : V ≠ 0)
    (par : cross U V=0) :
    (r:ℤ) ≤ K*|n|^3*sz U^2*sz V := by
  obtain ⟨x,W,R,xp,eq,j⟩ := MeshSharp.primitive uz
  have wn := MeshContact.dot_ne j
  have szw : sz W ≤ sz U := by
    rw [eq,sc_sz,abs_of_pos xp]
    exact le_mul_of_one_le_left (sz_nonneg W) xp
  rw [eq,cross_smul] at par
  have y' := MeshContact.primitive_multiple j (flip_cross ((smul_eq_zero.mp par).resolve_left xp.ne'))
  let m := dot R V
  have mn : m ≠ 0 := fun e => vz (y'.trans (by rw [show dot R V=0 from e,zero_smul]))
  have k : Seven.parallel r (m • W) (T r) := y' ▸ y
  obtain ⟨d,l,b,u⟩ := strip row h.pos k mn
  have low := g.2 _ _ (h.down l) (smul_ne_zero nn wn) u
  have vp := sz_pos vz
  have kp := g.1
  have wp := sz_pos wn
  have ev : sz V=|m| * sz W := (congrArg sz y').trans (sc_sz m W)
  calc
    _ ≤ _ := b
    _ ≤ K*sz (n • W)^3*|m| := mul_le_mul_of_nonneg_right low (abs_nonneg _)
    _ = K*|n|^3*sz W^2*sz V := by rw [sc_sz,ev];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp.le szw _) (by positivity)) vp.le

theorem distance (row : Row n T) (nn : n ≠ 0) (g : Cubic T S K)
    (e : Spot T S a q U) (f : Spot T S a r V) (ha : 0 < a) (par : cross U V=0) :
    (r:ℤ) ≤ (K*|n|^3)^3*(q:ℤ)^4 := by
  have b := same row nn g f.support f.line e.nz f.nz par
  have up := sz_pos e.nz
  have rp := f.support.pos
  have kp := g.1
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (r:ℤ)^2)
  calc
    _ = (r:ℤ)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) b 3
    _ = (K*|n|^3)^3*(sz U^3)^2*sz V^3 := by ring
    _ ≤ (K*|n|^3)^3*((q:ℤ)^2)^2*(r:ℤ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (e.size ha) _) (by positivity)) (f.size ha) (by have := sz_pos f.nz;positivity) (by positivity)
    _ = _ := by ring

#print axioms same
#print axioms distance
end
end Band

end ThreeCubesResearch.QC
