import Dec30QCSurgeRecurrence

/-! The starting conditions hold uniformly when the height multiplier varies linearly with the dyadic parameter. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem start_many (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) :
    ∀ᶠ b in atTop, ∀ k, 100*(mass S*reachCost k) ≤ b → Start n T S k b := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  have y : ∀ᶠ j in atTop, ∀ p ∈ S, Local.Guard n T p j :=
    (eventually_all_finset S).mpr fun p m => Local.guards row (f p m).1 s nc
  obtain ⟨N,t⟩ := eventually_atTop.1 y
  obtain ⟨d,h⟩ := eventually_atTop.1 ((Patch.window nc row s).and (Patch.rank row s no))
  filter_upwards [Patch.rank row s no,eventually_ge_atTop 100000000000000,
    eventually_ge_atTop (mass S*N),eventually_ge_atTop d] with b v bp a l
  intro k g
  have gc : mass S*reachCost k ≤ b := by omega
  have c : reachCost k ≤ b := (Nat.le_mul_of_pos_left _ (mass_pos f)).trans gc
  have u : 2*k+1000 ≤ reachCost k := by unfold reachCost;omega
  have r : (2*k+1000)*mass S ≤ b := by rw [mul_comm];exact (Nat.mul_le_mul_left _ u).trans gc
  have e : Ready n T S k b := by
    refine ⟨bp,u.trans c,r,gc,c,f,v,?_⟩
    intro p m i w j x
    have z := w.trans (Nat.pow_le_pow_left (mass_bound f m) i)
    rw [← pow_mul] at z
    have q := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp z
    exact t j ((le_of_mul_le_mul_left (a.trans q) (mass_pos f)).trans x) p m
  obtain ⟨w,y0⟩ := h (b^2) (l.trans (le_self_pow₀ e.pos (by decide)))
  have z : b ≤ Surge.ceiling S k b := le_trans (by unfold limit;omega : b ≤ limit (k*b) b)
    (ceil_low f _ _)
  refine ⟨e,by omega,z,?_,?_,w,y0,no⟩
  · unfold Surge.ceiling
    rw [total,← mul_assoc,← mul_assoc,sq]
    rw [← mul_assoc] at g
    exact Nat.mul_le_mul_right _ g
  · have r0 := (e.log (le_refl (b^2))).trans (pow_le_pow_right₀ (by decide) z)
    exact_mod_cast r0

def sizeCost (S : Finset ℕ) (G : ℕ) := 1000000000000000*mass S ≤ G

theorem cost_le (f : Active T S) (z : sizeCost S G) : 1000000000000000 ≤ G :=
  (Nat.le_mul_of_pos_right _ (mass_pos f)).trans z

theorem variable_bound (z : sizeCost S G) (l : j ≤ k+2) :
    100*(mass S*reachCost j) ≤ G*(k+100) := by
  apply le_trans _ (Nat.mul_le_mul_right _ z)
  unfold reachCost
  rw [show 100*(mass S*(10000000000*(j+100)))=mass S*(1000000000000*(j+100)) by ring,
    show 1000000000000000*mass S*(k+100)=mass S*(1000000000000000*(k+100)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms start_many
#print axioms variable_bound
end
end Swell

end ThreeCubesResearch.QC
