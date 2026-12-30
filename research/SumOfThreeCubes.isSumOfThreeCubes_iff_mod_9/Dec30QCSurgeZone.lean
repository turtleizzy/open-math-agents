import Dec30QCSurgeEarly

/-! A common dyadic window for the main, terminal, and projected observations. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def ceiling (S : Finset ℕ) (k b : ℕ) := mass S*limit (k*b) b

structure Start (n : ℤ) (T : ℕ → Vec) (S : Finset ℕ) (k b : ℕ) : Prop where
  ready : Ready n T S k b
  scope : Scope n T b (ceiling S k b)

theorem ceil_low (f : Active T S) (k b : ℕ) :
    limit (k*b) b ≤ ceiling S k b := Nat.le_mul_of_pos_left _ (mass_pos f)

theorem starts (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (k : ℕ) : ∀ᶠ b in atTop, Start n T S k b := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  obtain ⟨d,h⟩ := eventually_atTop.1 ((Patch.window nc row s).and (Patch.rank row s no))
  filter_upwards [ready row s no f k,eventually_ge_atTop (100*(mass S*reachCost k)),
    eventually_ge_atTop d] with b e g l
  have u : b ≤ b^2 := le_self_pow₀ e.pos (by decide)
  obtain ⟨w,y⟩ := h _ (l.trans u)
  have x := e.big
  have z : b ≤ ceiling S k b := le_trans (by unfold limit;omega : b ≤ limit (k*b) b)
    (ceil_low f _ _)
  refine ⟨e,by omega,z,?_,?_,w,y,no⟩
  · unfold ceiling
    rw [total,← mul_assoc,← mul_assoc,sq]
    rw [← mul_assoc] at g
    exact Nat.mul_le_mul_right _ g
  · have t := (e.log (le_refl (b^2))).trans (pow_le_pow_right₀ (by decide) z)
    exact_mod_cast t

theorem Start.top (e : Start n T S k b) (m : p ∈ S) (u : Scale p a b k) :
    p^(limit (k*a) a) ≤ 2^(ceiling S k b) := by
  apply (Nat.pow_le_pow_right u.hp.pos (e.ready.inner u)).trans
  rw [ceiling,pow_mul]
  exact Nat.pow_le_pow_left (mass_bound e.ready.active m) _

theorem Start.three (e : Start n T S k b) (m : p ∈ S) (u : Scale p a b k) : 3 ≤ a := by
  have w := u.low.trans (Nat.pow_le_pow_left (mass_bound e.ready.active m) a)
  rw [← pow_mul] at w
  have q := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp w
  have y := le_of_mul_le_mul_right (e.ready.ratio.trans
    (q.trans_eq (mul_comm _ _))) (mass_pos e.ready.active)
  omega

theorem Start.log (_e : Start n T S k b) : b^2 < 2^(2*b) := by
  rw [mul_comm 2 b,pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)

#print axioms starts
#print axioms Start.top
#print axioms Start.three
#print axioms Start.log
end
end Surge

end ThreeCubesResearch.QC
