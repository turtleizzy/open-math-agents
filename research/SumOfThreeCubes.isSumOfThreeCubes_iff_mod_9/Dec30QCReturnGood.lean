import Dec30QCReturnFree

/-! Uniform constants for a prime, the row, and all later strips. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Filter SumOfThreeCubes RootBarrier

structure Good (n : ℤ) (T : ℕ → Vec) (p a : ℕ) : Prop where
  window : Patch.Window n T a
  flat : Patch.Flat T a
  prime : p.Prime
  small : p ≤ a
  huge : 100000000000000 ≤ a
  simple : ∀ W R : Vec, dot R W=1 → Track p a W (atDepth T p a) → Simple W

theorem good (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Free T p) : ∀ᶠ a in atTop, Good n T p a := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  filter_upwards [Patch.window nc row s,Patch.rank row s no,eventually_ge_atTop p,
    eventually_ge_atTop 100000000000000,f.simple row hp] with a b r k l m
  exact ⟨b,r,hp,k,l,m⟩

theorem Good.abs (g : Good n T p a) : |n| ≤ a := by
  have y := g.window.cost
  have u : n.natAbs ≤ n.natAbs^2 := Nat.le_self_pow (by decide) _
  rw [← Int.natCast_natAbs]
  exact_mod_cast (by omega : n.natAbs ≤ a)

theorem Good.low (g : Good n T p a) (e : a ≤ j) : a < p^j :=
  e.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left g.prime.two_le _))

theorem Good.fn (g : Good n T p a) : Fit p a n :=
  ⟨g.prime,g.abs.trans (by exact_mod_cast (g.low le_rfl).le)⟩

theorem Good.nn (g : Good n T p a) : n ≠ 0 := fun e => g.window.nc 0 (by simp [e])

theorem Good.box (g : Good n T p a) (e : a ≤ j) : Box p (2*j) (atDepth T p j) := by
  apply Box.of_size g.prime
  refine le_of_not_gt fun u => (pow_lt_pow_left₀ u (by positivity) (by decide : (3:ℕ) ≠ 0)).not_ge ?_
  apply (g.window.growth _ (g.low e)).trans
  have u : (a:ℤ) ≤ p^j := by exact_mod_cast (g.low e).le
  rw [Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right u (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast g.prime.one_lt.le) (by omega)

#print axioms good
#print axioms Good.box
end
end Return

end ThreeCubesResearch.QC
