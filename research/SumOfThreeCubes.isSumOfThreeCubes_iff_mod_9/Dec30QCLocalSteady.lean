import Dec30QCLocalClassify
import Dec29SwitchGrowth

/-! Nonzero constant rows give short observations on every prime axis, including at level zero. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Filter RootBarrier SumOfThreeCubes

theorem nonzero_repr (e : IsSumOfThreeCubes n) : ∃ U : Vec, cube U=n ∧ U ≠ 0 := by
  by_cases g : n=0
  · exact ⟨![1,-1,0],by rw [g];decide,fun y => by simpa using congrFun y 0⟩
  obtain ⟨x,y,z,a⟩ := e
  have h : cube ![x,y,z]=n := a.symm
  exact ⟨_,h,fun d => g (h.symm.trans (by rw [d]; simp [cube]))⟩

set_option exponentiation.threshold 710000 in
theorem fixed_cost (hp : p.Prime) (x : ℤ) :
    ∀ᶠ j : ℕ in atTop, (j:ℤ)^700000*x ≤ ((p:ℤ)^j)^2 := by
  obtain ⟨a,b⟩ := ThreeCubesResearch.Switch.exponential x.natAbs 1 700000
  filter_upwards [eventually_ge_atTop a] with j y
  have l := (Nat.mul_le_mul_left x.natAbs (Nat.pow_le_pow_left
    (by omega : j ≤ 1+1*(j+1)) 700000)).trans (b j y).le
  have h : x.natAbs*j^700000 ≤ (p^j)^2 :=
    (l.trans (Nat.pow_le_pow_left hp.two_le _)).trans (Nat.le_self_pow (by decide) _)
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

theorem steady (hp : p.Prime) (u : U ≠ 0) : Collapse (fun _ => U) p := by
  have g : Grad U ≠ 0 := by
    obtain ⟨i,y⟩ := exists_coord u
    exact fun h => pow_ne_zero 2 y (congrFun h i)
  filter_upwards [fixed_cost hp (sz (Grad U)^3)] with j h
  exact ⟨_,g,⟨1,fun i => by simp [Grad]⟩,h⟩

#print axioms steady
end
end Local

end ThreeCubesResearch.QC
