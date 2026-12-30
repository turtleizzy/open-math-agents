import Dec30QCLeapReady

/-! The fixed logarithmic loss is absorbed by a single block uniformly across the prime interval. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

set_option exponentiation.threshold 1400100 in
theorem Ready.log (e : Ready n T S k b) (d : j ≤ b^2) : (j:ℤ)^700000 ≤ (2:ℤ)^b := by
  let y := b/1400000
  have p := e.big
  have h : 2800000 ≤ y := by unfold y;omega
  have q : b ≤ y^2 := by
    have a : b ≤ 1400000*(y+1) := by unfold y;omega
    nlinarith
  have t := q.trans (small_square (by omega))
  have f : j ≤ (2^y)^2 := d.trans (Nat.pow_le_pow_left t _)
  have g := Nat.pow_le_pow_left f 700000
  rw [← pow_mul,← pow_mul] at g
  exact_mod_cast g.trans (Nat.pow_le_pow_right (by decide) (by unfold y;omega : y*(2*700000) ≤ b))

theorem Ready.inner (_e : Ready n T S k b) (u : Scale p a b k) :
    limit (k*a) a ≤ limit (k*b) b := by
  rw [total,total]
  exact Nat.mul_le_mul_left _ u.le

theorem Ready.cost_log (e : Ready n T S k b) (u : Scale p a b k) :
    ((max b (limit (k*a) a):ℕ):ℤ)^700000 ≤ (p:ℤ)^a := by
  have y : limit (k*b) b ≤ b^2 := by rw [total,sq];exact Nat.mul_le_mul_right _ e.bound
  have z := max_le (le_self_pow₀ e.pos (by decide : (2:ℕ) ≠ 0)) ((e.inner u).trans y)
  exact (e.log z).trans (by exact_mod_cast u.low)

set_option exponentiation.threshold 710000 in
theorem Ready.wave (e : Ready n T S k b) (v0 : Obs T S q i v)
    (lo : 2^j ≤ q) (hi : q ≤ 2^(b^3)) (l : b ≤ j) (t : b+3*i ≤ j*2) :
    Patch.Wave T b q v := by
  have m := sz_pos v0.nz
  have z : b < q := l.trans_lt (Nat.lt_two_pow_self.trans_le lo)
  refine ⟨z,hi,v0.line,?_⟩
  have u : sz v ≤ (2:ℤ)^i := v0.box.size
  have w : (2:ℤ)^j ≤ q := by exact_mod_cast lo
  apply (mul_le_mul (e.log (le_self_pow₀ e.pos (by decide))) (pow_le_pow_left₀ m.le u 3)
    (by positivity) (by positivity)).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) w 2)
  rw [← pow_mul,← pow_add,← pow_mul,mul_comm i 3]
  exact pow_le_pow_right₀ (by decide) t

#print axioms Ready.log
#print axioms Ready.cost_log
#print axioms Ready.wave
end
end Leap

end ThreeCubesResearch.QC
