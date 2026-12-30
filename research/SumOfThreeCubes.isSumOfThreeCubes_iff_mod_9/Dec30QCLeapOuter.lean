import Dec30QCLeapJoin

/-! Two far-apart test ranges in the rank-one strip supply the tracking scale needed for the stronger bound. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

set_option exponentiation.threshold 710000 in
theorem Test.outer (u : Test T S k b q V) (big : 700000 ≤ a) (c : 2*k+120 ≤ a)
    (l : a^2 ≤ b) (w : b ≤ a^4) : Spot T S a q V := by
  have low : a^2 < q := by
    have z : a^2 ≤ 2*(k*b)+110*b := by omega
    exact (z.trans_lt Nat.lt_two_pow_self).trans_le u.low
  have high : q ≤ 2^(a^5) := by
    apply u.high.trans
    rw [show 2*(k*b)+120*b=(2*k+120)*b by ring,pow_succ' a 4]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul c w)
  have h : sz V ≤ (2:ℤ)^(k*b) := u.obs.box.size
  have vp := sz_pos u.obs.nz
  refine ⟨u.obs.support,low,high,u.obs.nz,u.obs.line,?_⟩
  apply (mul_le_mul (storage big l) (pow_le_pow_left₀ vp.le h 3)
    (by positivity) (by positivity)).trans
  have y : (2:ℤ)^(2*(k*b)+110*b) ≤ q := by exact_mod_cast u.low
  apply le_trans _ (pow_le_pow_left₀ (by positivity) y 2)
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem outer (e : Laws n T S a) (s : Slow 1 3 T) (f : Active T S)
    (big : 700000 ≤ a) (ka : 2*k+120 ≤ a)
    (j : ¬ Gap T S k (a^2)) (l : ¬ Gap T S k (a^4)) :
    ∃ W r, Last n T S r (a+k*a^2) W ∧ 2^((k+100)*a^4) ≤ r := by
  have u : a^2 ≤ a^4 := pow_le_pow_right₀ e.pos (by decide)
  obtain ⟨p,U,x⟩ := test j
  obtain ⟨q,V,y⟩ := test l
  have z := e.flat _ _ _ _ (x.outer big ka le_rfl u) (y.outer big ka u le_rfl)
  obtain ⟨W,r,b,h⟩ := terminal e s f x.obs y.obs z
  refine ⟨W,r,b,lower y.obs h ?_⟩
  apply le_trans _ y.low
  exact Nat.pow_le_pow_right (by decide) (by rw [add_mul];omega)

#print axioms Test.outer
#print axioms outer
end
end Leap

end ThreeCubesResearch.QC
