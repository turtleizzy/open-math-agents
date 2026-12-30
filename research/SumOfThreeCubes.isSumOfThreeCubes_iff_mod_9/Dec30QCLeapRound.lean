import Dec30QCLeapOuter

/-! Rounding the last modulus to the common dyadic parameter preserves the needed separation. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem round (c : k+100 ≤ j) (lo : 2^((k+100)*j) ≤ r) :
    ∃ b, j ≤ b ∧ 2^(k*b+100*b) ≤ r ∧ r ≤ 2^(k*b+101*b) := by
  let g := Nat.log 2 r
  have y : 0 < r := (pow_pos (by decide) _).trans_le lo
  have low : 2^g ≤ r := Nat.pow_log_le_self _ y.ne'
  have high : r < 2^(g+1) := Nat.lt_pow_succ_log_self (by decide) _
  have z := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ) < 2)).mp (lo.trans_lt high)
  let b := g/(k+100)
  have x : j ≤ b := (Nat.le_div_iff_mul_le (by omega : 0 < k+100)).mpr
    (by rw [mul_comm];omega)
  have t : (k+100)*b ≤ g := Nat.mul_div_le _ _
  have m : g < (k+100)*(b+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [add_mul] at t
  rw [mul_add,add_mul,mul_one] at m
  exact ⟨b,x,(Nat.pow_le_pow_right (by decide) t).trans low,
    high.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem scale_small (big : 700000 ≤ a) (c : 2*k+120 ≤ a) :
    120000*(a+k*a^2) ≤ a^4 := by
  have e : k*a^2 ≤ a^3 := by
    rw [pow_succ' a 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have h : a ≤ a^3 := le_self_pow₀ (by omega) (by decide)
  have v : 700000*a^3 ≤ a^4 := by
    rw [pow_succ' a 3]
    exact Nat.mul_le_mul_right _ big
  omega

theorem choose (e : Laws n T S a) (s : Slow 1 3 T) (f : Active T S)
    (big : 700000 ≤ a) (ka : 2*k+120 ≤ a) (kp : 100 ≤ k)
    (h : ∀ b, a ≤ b → Ready n T S k b) :
    ∃ b, a ≤ b ∧ Gap T S k b := by
  have l : a ≤ a^2 := le_self_pow₀ e.pos (by decide)
  have u : a ≤ a^4 := le_self_pow₀ e.pos (by decide)
  by_cases j : Gap T S k (a^2)
  · exact ⟨_,l,j⟩
  by_cases w : Gap T S k (a^4)
  · exact ⟨_,u,w⟩
  obtain ⟨W,r,t,y⟩ := outer e s f big ka j w
  obtain ⟨b,b0,m,g⟩ := round (by omega) y
  have p := u.trans b0
  have v := h b p
  have frame : Frame n T S a b k (a+k*a^2) r W :=
    ⟨v,e,t,kp,by omega,(scale_small big ka).trans b0,m,g⟩
  rcases frame.gap with q|q
  · exact ⟨b,p,q⟩
  exact ⟨_,p.trans (le_self_pow₀ v.pos (by decide)),q⟩

#print axioms round
#print axioms scale_small
#print axioms choose
end
end Leap

end ThreeCubesResearch.QC
