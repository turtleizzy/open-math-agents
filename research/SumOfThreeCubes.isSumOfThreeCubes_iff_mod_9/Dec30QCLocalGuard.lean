import Dec30QCLocalClash

/-! Deeply zero squared coordinates come from exactly zero local coordinates, with no independence assumption. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Filter SumOfThreeCubes RootBarrier

def Vanish (T : ℕ → Vec) (p : ℕ) (j : Fin 3) :=
  ∀ i : ℕ, (p:ℤ)^i ∣ atDepth T p i j

theorem stable (row : Row n T) (hp : p.Prime) :
    ∀ᶠ a in atTop, ∀ j, (p:ℤ)^a ∣ atDepth T p a j ^ 2 → Vanish T p j := by
  refine eventually_all.mpr fun j => ?_
  by_cases v : Vanish T p j
  · exact Eventually.of_forall fun _ _ => v
  unfold Vanish at v
  push Not at v
  obtain ⟨i,y⟩ := v
  filter_upwards [eventually_ge_atTop (2*i)] with a s h
  have c := (pow_dvd_pow (p:ℤ) (by omega : i*2 ≤ a)).trans h
  rw [pow_mul,IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)] at c
  exact (y ((dvd_sub_right c).mp ((deeper row hp (by omega : i ≤ a)).dvd j))).elim

structure Guard (n : ℤ) (T : ℕ → Vec) (p a : ℕ) : Prop where
  window : Patch.Window n T a
  prime : p.Prime
  small : p ≤ a
  huge : 100000000000000 ≤ a
  zeros : ∀ j, (p:ℤ)^a ∣ atDepth T p a j ^ 2 → Vanish T p j

theorem guards (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    : ∀ᶠ a in atTop, Guard n T p a := by
  filter_upwards [Patch.window nc row s,eventually_ge_atTop p,
    eventually_ge_atTop 100000000000000,stable row hp] with a b k l m
  exact ⟨b,hp,k,l,m⟩

theorem Guard.abs (g : Guard n T p a) : |n| ≤ a := by
  have y := g.window.cost
  have u : n.natAbs ≤ n.natAbs^2 := Nat.le_self_pow (by decide) _
  rw [← Int.natCast_natAbs]
  exact_mod_cast (by omega : n.natAbs ≤ a)

theorem Guard.low (g : Guard n T p a) (e : a ≤ j) : a < p^j :=
  e.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left g.prime.two_le _))

theorem Guard.fn (g : Guard n T p a) : Fit p a n :=
  ⟨g.prime,g.abs.trans (by exact_mod_cast (g.low le_rfl).le)⟩

theorem Guard.nn (g : Guard n T p a) : n ≠ 0 := fun e => g.window.nc 0 (by simp [e])

theorem Guard.box (g : Guard n T p a) (e : a ≤ j) : Box p (2*j) (atDepth T p j) := by
  apply Box.of_size g.prime
  refine le_of_not_gt fun u => (pow_lt_pow_left₀ u (by positivity) (by decide : (3:ℕ) ≠ 0)).not_ge ?_
  apply (g.window.growth _ (g.low e)).trans
  have u : (a:ℤ) ≤ p^j := by exact_mod_cast (g.low e).le
  rw [Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right u (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast g.prime.one_lt.le) (by omega)

#print axioms guards
#print axioms Guard.box

theorem Guard.zero (g : Guard n T p a) (u : dot R W=1) (v : Track p a W (atDepth T p a))
    (j : Fin 3) (z : W j=0) : Vanish T p j := by
  have y := v.mult u j
  rw [Pi.smul_apply,smul_eq_mul,z,mul_zero] at y
  exact g.zeros j (Int.modEq_zero_iff_dvd.mp y)

#print axioms Guard.zero
end
end Local

end ThreeCubesResearch.QC
