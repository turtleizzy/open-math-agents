import Dec30QCReturnGood

/-! A short gradient-line observation at a single index gives a wave on all relevant strips. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Thin (T : ℕ → Vec) (p j : ℕ) (v : Vec) : Prop where
  pos : 0 < j
  nz : v ≠ 0
  line : Seven.parallel (p^j) v (atDepth T p j)
  tiny : (j:ℤ)^700000*sz v^3 ≤ ((p:ℤ)^j)^2

set_option exponentiation.threshold 710000 in
theorem Thin.box (e : Thin T p j v) (hp : p.Prime) : Box p (j-j/3) v := by
  have q := sz_pos e.nz
  have k : (1:ℤ) ≤ j := by exact_mod_cast e.pos
  have b : Fit p (j*2) (sz v^3) := by
    refine ⟨hp,?_⟩
    rw [pow_mul,abs_of_pos (by positivity)]
    exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ k)).trans e.tiny
  exact Box.of_size hp ((le_abs_self _).trans (b.root (by omega) (by decide)).le)

set_option exponentiation.threshold 710000 in
theorem Thin.wave (e : Thin T p j v) (g : Good n T p a) (s : a ≤ j) (r : j ≤ a^2) :
    Patch.Wave T a (p^j) v := by
  have z : p ≤ 2^a := g.small.trans Nat.lt_two_pow_self.le
  refine ⟨g.low s,?_,e.line,?_⟩
  · apply (Nat.pow_le_pow_left z j).trans
    rw [← pow_mul,pow_succ']
    exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ r)
  · rw [Nat.cast_pow]
    have := sz_pos e.nz
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast s : (a:ℤ) ≤ j) _) (by positivity)).trans e.tiny

#print axioms Thin.box
#print axioms Thin.wave
end
end Return

end ThreeCubesResearch.QC
