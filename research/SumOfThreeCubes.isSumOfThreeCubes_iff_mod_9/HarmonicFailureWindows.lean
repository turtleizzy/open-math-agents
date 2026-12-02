import CubicHarmonicIntervalOverlap
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A positive lower harmonic density forces a logarithmically dense set
in infinitely many ordinary dyadic intervals. -/
noncomputable section
namespace ThreeCubesResearch.HarmonicFailureWindows
open Finset Filter DegreeOnePrimeEuler
open scoped Classical Topology

def below (E : ℕ → Prop) (X : ℕ) := (Nat.primesBelow (X+1)).filter E
def window (E : ℕ → Prop) (j : ℕ) := below E (2^(j+1)) \ below E (2^j)

theorem mem_window {E : ℕ → Prop} {j p : ℕ} :
    p∈window E j ↔ 2^j<p ∧ p≤2^(j+1) ∧ p.Prime ∧ E p := by
  constructor
  · intro h
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp h
    obtain ⟨mem,ep⟩ := mem_filter.mp yes
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp mem
    refine ⟨?_,by omega,pr,ep⟩
    by_contra! low
    exact no (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,pr⟩,ep⟩)
  · rintro ⟨lo,hi,pr,ep⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,pr⟩,ep⟩,?_⟩
    intro h
    obtain ⟨lt,_⟩ := Nat.mem_primesBelow.mp (mem_filter.mp h).1
    omega

theorem increment (E : ℕ → Prop) (j : ℕ) :
    exceptionalMass E (2^(j+1))-exceptionalMass E (2^j) ≤ (window E j).card/(2:ℝ)^j := by
  have inc : 2^j≤2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [exceptionalMass,exceptionalMass,←sum_sdiff_eq_sub
    (filter_subset_filter E (Nat.primesBelow_mono (Nat.succ_le_succ inc)))]
  change (∑p∈window E j,(1:ℝ)/p)≤_
  have one (p) (hp:p∈window E j) : (1:ℝ)/p≤1/(2:ℝ)^j :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (mem_window.mp hp).1.le)
  exact (sum_le_sum one).trans_eq (by simp [div_eq_mul_inv])

theorem dense_windows {E : ℕ → Prop} {c : ℝ} (cp : 0<c)
    (mass : ∀ᶠ X : ℕ in atTop,c*Real.log (Real.log X)≤exceptionalMass E X) :
    ∃ B : ℕ, 0<B ∧ ∀ L : ℕ, ∃ j : ℕ, L≤j ∧ 2^j≤B*(j+1)*(window E j).card := by
  obtain ⟨B,hB⟩ := exists_nat_gt (2/c)
  have bp : (0:ℝ)<B := (by positivity : (0:ℝ)<2/c).trans hB
  have alpha : (1:ℝ)/B < c := (div_lt_iff₀ bp).mpr (by
    have h := (div_lt_iff₀ cp).mp hB
    linarith [mul_comm (B:ℝ) c])
  refine ⟨B,by exact_mod_cast bp,?_⟩
  intro L
  by_contra! thin
  have small (j : ℕ) (hj : L≤j) :
      exceptionalMass E (2^(j+1))-exceptionalMass E (2^j) ≤ (1/(B:ℝ))/(j+1) := by
    apply (increment E j).trans
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2^j) (by positivity : 0<(j:ℝ)+1)).mpr
    have size : (B:ℝ)*((j:ℝ)+1)*(window E j).card ≤ (2:ℝ)^j := by exact_mod_cast (thin j hj).le
    calc _ ≤ (2:ℝ)^j/(B:ℝ) := (le_div_iff₀ bp).mpr (by nlinarith only [size])
         _ = _ := by ring
  have cumulative (k : ℕ) :
      exceptionalMass E (2^(L+k)) ≤ exceptionalMass E (2^L)+(1/(B:ℝ))*((harmonic k:ℚ):ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := small (L+k) (Nat.le_add_right ..)
      have sub : (1/(B:ℝ))/((L+k:ℕ)+1) ≤ (1/(B:ℝ))/(k+1) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact_mod_cast Nat.succ_le_succ (Nat.le_add_left k L)
      rw [harmonic_succ];push_cast
      change exceptionalMass E (2^(L+k+1))≤_
      have a := step.trans sub
      linarith [show (1/(B:ℝ))*(harmonic k+(↑k+1:ℝ)⁻¹) =
        (1/(B:ℝ))*harmonic k+(1/(B:ℝ))/(k+1) by ring]
  obtain ⟨K,large⟩ := eventually_atTop.mp mass
  let C := exceptionalMass E (2^L) + 1/(B:ℝ) - c*Real.log (Real.log 2)
  have grows := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (C/(c-1/(B:ℝ)))
  obtain ⟨k,hk,kk,hlog⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop K).and grows)).exists
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have kw : k ≤ 2^(L+k) := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have lb := large (2^(L+k)) (kk.trans kw)
  have p2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have logid : Real.log (Real.log ((2^(L+k):ℕ):ℝ))=Real.log ((L+k:ℕ):ℝ)+Real.log (Real.log 2) := by
    push_cast
    rw [Real.log_pow,Real.log_mul (by positivity) p2.ne']
    push_cast
    rfl
  have lh := Real.log_le_log kp (show (k:ℝ)≤((L+k:ℕ):ℝ) by exact_mod_cast Nat.le_add_left k L)
  have hb := cumulative k
  have hh := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (show 0≤1/(B:ℝ) by positivity)
  rw [logid] at lb
  have tail := (div_lt_iff₀ (sub_pos.mpr alpha)).mp hlog
  dsimp only [C] at tail
  dsimp only [Function.comp_apply] at tail
  nlinarith only [lb,hb,hh,tail,mul_le_mul_of_nonneg_left lh cp.le]

#print axioms dense_windows
end ThreeCubesResearch.HarmonicFailureWindows
