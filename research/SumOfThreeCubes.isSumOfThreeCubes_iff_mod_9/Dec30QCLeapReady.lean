import Dec30QCLeapScale

/-! One large dyadic scale controls all prime axes, logarithmic factors and strip heights. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def reachCost (k : ℕ) := 10000000000*(k+100)

theorem total (k b : ℕ) : limit (k*b) b=reachCost k*b := by
  unfold limit reachCost
  ring

structure Ready (n : ℤ) (T : ℕ → Vec) (S : Finset ℕ) (k b : ℕ) : Prop where
  big : 100000000000000 ≤ b
  huge : 2*k+1000 ≤ b
  ratio : (2*k+1000)*mass S ≤ b
  cost : mass S*reachCost k ≤ b
  bound : reachCost k ≤ b
  active : Active T S
  flat : Patch.Flat T b
  guards : ∀ p ∈ S, ∀ a : ℕ, 2^b ≤ p^a → ∀ j, a ≤ j → Local.Guard n T p j

theorem ready (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (k : ℕ) : ∀ᶠ b in atTop, Ready n T S k b := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  have y : ∀ᶠ j in atTop, ∀ p ∈ S, Local.Guard n T p j :=
    (eventually_all_finset S).mpr fun p m => Local.guards row (f p m).1 s nc
  obtain ⟨N,t⟩ := eventually_atTop.1 y
  filter_upwards [Patch.rank row s no,eventually_ge_atTop 100000000000000,
    eventually_ge_atTop (2*k+1000),eventually_ge_atTop ((2*k+1000)*mass S),
    eventually_ge_atTop (mass S*reachCost k),eventually_ge_atTop (reachCost k),
    eventually_ge_atTop (mass S*N)] with b v p u d c g a
  refine ⟨p,u,d,c,g,f,v,?_⟩
  intro r m i h j l
  have w := h.trans (Nat.pow_le_pow_left (mass_bound f m) i)
  rw [← pow_mul] at w
  have q := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp w
  exact t j ((le_of_mul_le_mul_left (a.trans q) (mass_pos f)).trans l) r m

theorem Ready.pos (e : Ready n T S k b) : 0 < b := by have := e.big;omega

theorem Ready.cost_le (e : Ready n T S k b) :
    mass S*limit (k*b) b ≤ b^2 := by
  rw [total,← mul_assoc,sq]
  exact Nat.mul_le_mul_right _ e.cost

theorem Ready.height (e : Ready n T S k b) (m : p ∈ S) :
    p^(limit (k*b) b) ≤ 2^(b^3) := by
  apply (Nat.pow_le_pow_left (mass_bound e.active m) _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (e.cost_le.trans (pow_le_pow_right₀ e.pos (by decide)))

#print axioms ready
#print axioms Ready.height
end
end Leap

end ThreeCubesResearch.QC
