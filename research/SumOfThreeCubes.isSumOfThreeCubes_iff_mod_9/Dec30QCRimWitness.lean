import Dec30QCRimInterval

/-! A violation of the polynomial lower bound in either test interval gives a wave in the same rank-one strip. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

set_option exponentiation.threshold 710000 in
theorem storage (a0 : 700000 ≤ a) (l : a^2 ≤ b) : ((a:ℤ)^2)^700000 ≤ (2:ℤ)^b := by
  have t : a*700000 ≤ b := by nlinarith
  have s : (a:ℤ)^2 ≤ (2:ℤ)^a := by exact_mod_cast small_square (by omega : 4 ≤ a)
  apply (pow_le_pow_left₀ (by positivity) s _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by decide) t

set_option exponentiation.threshold 710000 in
theorem witness (a0 : 700000 ≤ a) (ka : 6*k+1 ≤ a)
    (l : a^2 ≤ b) (u : b ≤ a^4) (e : ¬ Interval T S k b) :
    ∃ q v, Obs T S q (k*b) v ∧ Spot T S a q v ∧ 2^((4*k+1)*b) ≤ q := by
  unfold Interval at e
  push Not at e
  obtain ⟨q,y,w,z,v,t,r,h⟩ := e
  have m : a^2 < q := by
    have c : a^2 ≤ (4*k+1)*b := l.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (c.trans_lt Nat.lt_two_pow_self).trans_le w
  have g : q ≤ 2^(a^5) := by
    rw [pow_succ' a 4]
    exact z.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul ka u))
  have d := Box.of_size Nat.prime_two h
  refine ⟨q,v,⟨y,t,r,d⟩,⟨y,m,g,t,r,?_⟩,w⟩
  have vp := sz_pos t
  apply (mul_le_mul (storage a0 l) (pow_le_pow_left₀ vp.le h 3)
    (by positivity) (by positivity)).trans
  have q0 : (2:ℤ)^((4*k+1)*b) ≤ q := by exact_mod_cast w
  apply le_trans _ (pow_le_pow_left₀ (by positivity) q0 2)
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by nlinarith)

#print axioms storage
#print axioms witness
end
end Rim

end ThreeCubesResearch.QC
