import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact numerical and algebraic steps of the weighted sieve.
The prime sums, linear sieve estimates and isogeny formula are paper inputs. -/
namespace ThreeCubesResearch.WeightedCubeShift
open Finset Real

/-- Strict margin for the limiting one-dimensional sieve losses. -/
theorem log_margin :
    log 4 + 4/5 * (log (16/5) + 1/4 * log (4/15)) < 19/10 * log 3 := by
  have h := Real.log_lt_log (show 0 < (2:ℝ)^28*2 by norm_num)
    (show (2:ℝ)^28*2 < 3^11*5^5 by norm_num)
  rw [log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),
      log_pow,log_pow,log_pow] at h
  have h' := Real.log_lt_log (show (0:ℝ)<3 by norm_num) (show (3:ℝ)<2^2 by norm_num)
  rw [log_pow] at h'
  rw [log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),
    show (4:ℝ)=2^2 by norm_num,show (16:ℝ)=2^4 by norm_num,
    show (15:ℝ)=3*5 by norm_num,log_mul (by norm_num) (by norm_num),log_pow,log_pow]
  norm_num at h h' ⊢
  linarith only [h,h']

noncomputable def cost (good : ℕ → Bool) (p : ℕ) : ℝ := if good p then 8/5 else 2
noncomputable def penalty (good : ℕ → Bool) (Y : ℝ) (p : ℕ) : ℝ :=
  max 0 (cost good p - 101/50 * (log p / log Y))

theorem weight_cutoff (good : ℕ → Bool) {Y : ℝ} (hY : 1 < Y) (S : Finset ℕ)
    (hp : ∀ p ∈ S, 0 < p) (hm : (∏ p ∈ S, (p:ℝ)) ≤ Y^3)
    (hw : (∑ p ∈ S, penalty good Y p) < 19/10) :
    S.card ≤ 4 ∧ (S.card = 4 → ∃ p ∈ S, good p = true) := by
  have lp := Real.log_pos hY
  have pos : ∀ p ∈ S, (0:ℝ) < p := fun p h => Nat.cast_pos.mpr (hp p h)
  have he := Real.log_le_log (Finset.prod_pos pos) hm
  rw [Real.log_prod (fun p h => (pos p h).ne'),Real.log_pow] at he
  have hs : (∑ p ∈ S, log p / log Y) ≤ 3 := by
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ lp).mpr
    norm_num at he
    exact he
  have hcost : (∑ p ∈ S, cost good p) < 8 := by
    have h := Finset.sum_le_sum (s:=S) (f:=fun p : ℕ => cost good p - 101/50 * (log p / log Y))
      (g:=fun p => penalty good Y p) (fun _ _ => le_max_right _ _)
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at h
    linarith only [h,hw,hs]
  constructor
  · have h : (∑ _p ∈ S, (8/5:ℝ)) ≤ ∑ p ∈ S, cost good p := by
      apply Finset.sum_le_sum
      intro p _
      unfold cost
      split <;> norm_num
    rw [Finset.sum_const,nsmul_eq_mul] at h
    have lt : (S.card:ℝ) < 5 := by linarith only [h,hcost]
    have : S.card < 5 := by exact_mod_cast lt
    omega
  · intro n
    by_contra! none
    have h : ∑ p ∈ S, cost good p = ∑ _p ∈ S, (2:ℝ) :=
      Finset.sum_congr rfl (fun p hp' => by simp [cost,none p hp'])
    rw [h,Finset.sum_const,nsmul_eq_mul,n] at hcost
    norm_num at hcost

private theorem cube_mod (a : ℤ) :
    (a^3%9=0 ∧ 3∣a) ∨ a^3%9=1 ∨ a^3%9=8 := by
  have h : a^3%9=(a%9)^3%9 := Int.ModEq.pow 3 (show a≡a%9 [ZMOD 9] by simp [Int.ModEq])
  have lo := Int.emod_nonneg a (by decide : (9:ℤ)≠0)
  have hi := Int.emod_lt_of_pos a (by decide : (0:ℤ)<9)
  interval_cases e : a%9 <;> norm_num [e] at h <;> omega

/-- A unit class on the local isogeny descent at three must be a cube
when the twisting parameter is congruent to minus one. -/
theorem local_cubic {a D u v w : ℤ} (ha : ¬3 ∣ a) (hD : D%9=8)
    (prim : ¬3 ∣ u ∨ ¬3 ∣ v) (eq : w^3 ≡ a*(a*u^3+D*v^3) [ZMOD 9]) :
    a%9=1 ∨ a%9=8 := by
  have h (s : ℤ) : s ≡ s%9 [ZMOD 9] := by simp [Int.ModEq]
  have he : w^3%9 = (a%9*(a%9*(u^3%9)+D%9*(v^3%9)))%9 :=
    eq.trans ((h a).mul (((h a).mul (h (u^3))).add ((h D).mul (h (v^3)))))
  rw [hD] at he
  have ad : a%9=1 ∨ a%9=2 ∨ a%9=4 ∨ a%9=5 ∨ a%9=7 ∨ a%9=8 := by omega
  rcases ad with e|e|e|e|e|e <;> rw [e] at he ⊢ <;> try omega
  all_goals
    rcases cube_mod u with ⟨hu,_⟩|hu|hu <;> rcases cube_mod v with ⟨hv,_⟩|hv|hv <;>
      rw [hu,hv] at he <;> norm_num at he <;> have := cube_mod w <;> omega

theorem proper_local {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (S : Submodule L V) (g : V) (bad : g ∉ S) :
    Module.finrank L S + 1 ≤ Module.finrank L V := by
  have nt : S ≠ ⊤ := fun h => bad (by rw [h]; exact Submodule.mem_top)
  exact Submodule.finrank_lt nt

theorem seven {r w a b m : ℕ} (count : w≤4) (cheap : w=4 → 0<r)
    (par : r%2=0) (space : a≤w) (ratio : a=b+r) (bound : m+1≤a+b) : m≤5 := by
  omega

theorem eight {r w a b m : ℕ} (count : w≤4) (cheap : w=4 → a<w)
    (par : r%2=1) (space : a≤w) (ratio : a+1=b+r) (bound : m+1≤a+b) : m≤5 := by
  omega

end ThreeCubesResearch.WeightedCubeShift
