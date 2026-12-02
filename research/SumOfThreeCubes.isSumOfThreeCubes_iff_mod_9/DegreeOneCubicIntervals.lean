import DegreeOneCubicMass
import Mathlib.Data.Nat.Log

/-! From the lower bound at integer powers of eight to all upper endpoints. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler
open Finset Filter PrimeDenominatorForms
open scoped Classical Topology

def rootSum (a b c d : ℤ) (Y : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesBelow (Y+1)).filter (HasRoot a b c d), (1:ℝ)/p

theorem rootSum_mono (a b c d : ℤ) : Monotone (rootSum a b c d) := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Nat.primesBelow_mono (Nat.succ_le_succ h)))
    (fun _ _ _ => by positivity)

theorem all_upper_endpoints (a b c d : ℤ) (irr : Irreducible (polynomial a b c d)) :
    ∃ A D : ℝ, 0<A ∧ ∀ᶠ Y:ℕ in atTop,
      Real.log (Real.log Y) ≤ A*rootSum a b c d Y + D := by
  obtain ⟨c₀,hc,b₀,A,D,hA,h⟩ := cubic_prime_root_mass a b c d irr
  have eight : 0<Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨A,D+Real.log (4*Real.log 8/c₀),hA,?_⟩
  filter_upwards [eventually_ge_atTop (8^(2*b₀+2))] with Y hy
  have bylog := Nat.le_log_of_pow_le (by decide : 1<8) hy
  let k := Nat.log 8 Y
  let j := k-b₀
  have jpos : 0<j := by dsimp [j,k]; omega
  have jk : j+b₀=k := by dsimp [j,k]; omega
  have cmp : k+1≤4*j := by dsimp [j,k]; omega
  have ybig : 1<Y := by
    have pow : 8^2≤8^(2*b₀+2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ypos : (0:ℝ)<Y := by exact_mod_cast (by omega : 0<Y)
  have lpos : 0<Real.log Y := Real.log_pos (by exact_mod_cast ybig)
  have up : (Y:ℝ) ≤ 8^(k+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<8) Y).le
  have up' := Real.log_le_log ypos up
  rw [Real.log_pow] at up'
  have upmul : Real.log Y ≤ (4*Real.log 8/c₀)*(c₀*j) := by
    have large : ((k+1:ℕ):ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast cmp
    have eq : (4*Real.log 8/c₀)*(c₀*j)=(4*(j:ℝ))*Real.log 8 := by field_simp
    rw [eq]
    exact up'.trans (mul_le_mul_of_nonneg_right large eight.le)
  have last := Real.log_le_log lpos upmul
  rw [Real.log_mul (by positivity) (by positivity)] at last
  have ltY : 8^(j+b₀)≤Y := jk ▸ Nat.pow_log_le_self 8 (by omega)
  have lower := h j jpos
  change Real.log (c₀*j) ≤ A*rootSum a b c d (8^(j+b₀)) + D at lower
  have order := mul_le_mul_of_nonneg_left (rootSum_mono a b c d ltY) hA.le
  linarith

#print axioms all_upper_endpoints
end ThreeCubesResearch.DegreeOnePrimeEuler
