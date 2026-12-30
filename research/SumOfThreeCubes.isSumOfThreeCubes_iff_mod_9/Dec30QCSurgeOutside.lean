import Dec30QCSurgeJoin

/-! Two scale tests in the rank-one band supply the last modulus. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}
set_option exponentiation.threshold 710000 in
theorem Trial.outer (u : Trial T S k b q V) (big : 700000 ≤ a) (c : 3*k+120 ≤ a)
    (l : a^2 ≤ b) (w : b ≤ a^4) : Spot T S a q V := by
  have low : a^2 < q := by
    have z : a^2 ≤ 3*(k*b)+110*b := by omega
    exact (z.trans_lt Nat.lt_two_pow_self).trans_le u.low
  have high : q ≤ 2^(a^5) := by
    apply u.high.trans
    rw [show 3*(k*b)+120*b=(3*k+120)*b by ring,pow_succ' a 4]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul c w)
  have h : sz V ≤ (2:ℤ)^(2*(k*b)) := u.obs.box.size
  have vp := sz_pos u.obs.nz
  refine ⟨u.obs.support,low,high,u.obs.nz,u.obs.line,?_⟩
  apply (mul_le_mul (storage big l) (pow_le_pow_left₀ vp.le h 3)
    (by positivity) (by positivity)).trans
  have y : (2:ℤ)^(3*(k*b)+110*b) ≤ q := by exact_mod_cast u.low
  apply le_trans _ (pow_le_pow_left₀ (by positivity) y 2)
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem outside (e : Laws n T S a) (s : Slow 1 3 T) (f : Active T S)
    (big : 700000 ≤ a) (ka : 3*k+120 ≤ a)
    (j : ¬ Clear T S k (a^2)) (l : ¬ Clear T S k (a^4)) :
    ∃ W r, Last n T S r (a+2*(k*a^2)) W ∧ 2^((k+100)*a^4) ≤ r := by
  have u : a^2 ≤ a^4 := pow_le_pow_right₀ e.pos (by decide)
  obtain ⟨p,U,x⟩ := trial j
  obtain ⟨q,V,y⟩ := trial l
  have z := e.flat _ _ _ _ (x.outer big ka le_rfl u) (y.outer big ka u le_rfl)
  obtain ⟨W,r,b,h⟩ := terminal e s f x.obs y.obs z
  refine ⟨W,r,b,lower y.obs h ?_⟩
  apply le_trans _ y.low
  exact Nat.pow_le_pow_right (by decide) (by rw [add_mul];omega)

theorem fitted (big : 700000 ≤ a) (c : 3*k+120 ≤ a) :
    120000*(a+2*(k*a^2)) ≤ a^4 := by
  have e : k*a^2 ≤ a^3 := by
    rw [pow_succ' a 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have h : a ≤ a^3 := le_self_pow₀ (by omega) (by decide)
  have v : 700000*a^3 ≤ a^4 := by
    rw [pow_succ' a 3]
    exact Nat.mul_le_mul_right _ big
  omega

theorem select (e : Laws n T S a) (s : Slow 1 3 T) (f : Active T S)
    (big : 700000 ≤ a) (ka : 3*k+120 ≤ a) (kp : 100 ≤ k)
    (h : ∀ b, a ≤ b → Start n T S k b) :
    ∃ b, a ≤ b ∧ Clear T S k b := by
  have l : a ≤ a^2 := le_self_pow₀ e.pos (by decide)
  have u : a ≤ a^4 := le_self_pow₀ e.pos (by decide)
  by_cases j : Clear T S k (a^2)
  · exact ⟨_,l,j⟩
  by_cases w : Clear T S k (a^4)
  · exact ⟨_,u,w⟩
  obtain ⟨W,r,t,y⟩ := outside e s f big ka j w
  obtain ⟨b,b0,m,g⟩ := round (by omega) y
  have p := u.trans b0
  have v := h b p
  have frame : Frame n T S a b k (a+2*(k*a^2)) r W :=
    ⟨v.ready,e,t,kp,by omega,(fitted big ka).trans b0,m,g⟩
  rcases gap_pair frame v with q|q
  · exact ⟨b,p,q⟩
  exact ⟨_,p.trans (le_self_pow₀ v.ready.pos (by decide)),q⟩


#print axioms Trial.outer
#print axioms outside
#print axioms fitted
#print axioms select
end
end Surge

end ThreeCubesResearch.QC
