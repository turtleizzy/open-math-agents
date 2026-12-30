import Dec30QCSurgeZone

/-! Trial observations at almost the determinant exponent fit both rank strips. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Trial (T : ℕ → Vec) (S : Finset ℕ) (k b q : ℕ) (V : Vec) : Prop where
  obs : Obs T S q (2*(k*b)) V
  low : 2^(3*(k*b)+110*b) ≤ q
  high : q ≤ 2^(3*(k*b)+120*b)

def Clear (T : ℕ → Vec) (S : Finset ℕ) (k b : ℕ) :=
  ∀ q, Supported S q → 2^(3*(k*b)+110*b) ≤ q → q ≤ 2^(3*(k*b)+120*b) →
    ∀ v, v ≠ 0 → Seven.parallel q v (T q) → (2:ℤ)^(2*(k*b)) < sz v

theorem trial (e : ¬ Clear T S k b) : ∃ q v, Trial T S k b q v := by
  unfold Clear at e
  push Not at e
  obtain ⟨q,y,l,u,v,z,g,w⟩ := e
  exact ⟨q,v,⟨y,z,g,Box.of_size Nat.prime_two w⟩,l,u⟩

theorem envelope (e : Ready n T S k b) : 3*(k*b^2)+120*b^2 ≤ b^3 := by
  have h : 3*k+120 ≤ b := by
    have := e.bound
    unfold reachCost at *
    omega
  exact (show 3*(k*b^2)+120*b^2=(3*k+120)*b^2 by ring).le.trans
    ((Nat.mul_le_mul_right _ h).trans_eq (pow_succ' b 2).symm)

theorem Trial.wave (x : Trial T S k b q V) (e : Ready n T S k b) :
    Patch.Wave T b q V := by
  have u : b ≤ b^2 := le_self_pow₀ e.pos (by decide)
  have g : 3*(k*b)+120*b ≤ b^3 :=
    le_trans (by gcongr : 3*(k*b)+120*b ≤ 3*(k*b^2)+120*b^2) (envelope e)
  exact e.wave x.obs x.low (x.high.trans (Nat.pow_le_pow_right (by decide) g)) (by omega) (by omega)

theorem Trial.late (x : Trial T S k (b^2) q V) (e : Ready n T S k b) :
    Patch.Wave T b q V := by
  have z : b ≤ b^2 := le_self_pow₀ e.pos (by decide)
  exact e.wave x.obs x.low (x.high.trans (Nat.pow_le_pow_right (by decide) (envelope e)))
    (by omega) (by omega)

set_option exponentiation.threshold 710000 in
theorem Start.upper (e : Start n T S k b) (x : Obs T S q i V)
    (low : 2^j ≤ q) (z : Patch.Wave T b q V)
    (u : 2*b ≤ j) (r : b+3*i ≤ j*2) : Patch.Wave T (b^2) q V := by
  have m := sz_pos x.nz
  have p := e.ready.pos
  refine ⟨(e.log.trans_le ((Nat.pow_le_pow_right (by decide) u).trans low)),
    z.high.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_left (le_self_pow₀ p (by decide)) _)),z.line,?_⟩
  have w : (2:ℤ)^j ≤ q := by exact_mod_cast low
  apply (mul_le_mul (e.ready.log (le_refl (b^2))) (pow_le_pow_left₀ m.le x.box.size 3)
    (by positivity) (by positivity)).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) w 2)
  push_cast
  rw [← pow_mul,← pow_add,← pow_mul,mul_comm i 3]
  exact pow_le_pow_right₀ (by decide) r

#print axioms Trial.wave
#print axioms Trial.late
#print axioms Start.upper
end
end Surge

end ThreeCubesResearch.QC
