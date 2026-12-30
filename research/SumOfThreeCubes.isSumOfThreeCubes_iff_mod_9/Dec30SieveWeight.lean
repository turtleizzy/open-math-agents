import Dec30SieveFlags

/-! Centered weights with respect to the restricted product measure. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable (S : Finset ℕ)

def thin (p : ℕ) : ℝ := ((p:ℝ)-1)/p

def mass (p : ℕ) : ℝ := if p ∈ S then thin p else 1

def mask (p : ℕ) : Plane := if p ∈ S then clean p else 1

def coeff (p : ℕ) : ℝ := if p ∈ S then thin p else (p:ℝ)/(p-1)

def wave (p : ℕ) : Plane := fun x => 1/(p:ℝ) - coeff S p*flag p x

def guard (S : Finset ℕ) : Plane := ∏ p ∈ S, clean p

def rho (S : Finset ℕ) : ℝ := ∏ p ∈ S, thin p

theorem mask_cycle (p : ℕ) : Cycle p (mask S p) := by
  unfold mask
  split
  · exact clean_cycle _
  exact Cycle.one _

theorem wave_cycle (p : ℕ) : Cycle p (wave S p) := by
  intro a b c d s t
  simp only [wave,flag_cycle p a b c d s t]

theorem mask_zero_one (p : ℕ) (x : ℕ × ℕ) : mask S p x=0 ∨ mask S p x=1 := by
  by_cases h : p ∈ S
  · rw [mask,if_pos h,clean]
    split <;> simp
  simp [mask,h]

theorem thin_pos (hp : p.Prime) : 0< thin p := by
  have a : (1:ℝ)< p := by exact_mod_cast hp.one_lt
  exact div_pos (by linarith) (by linarith)

theorem thin_le (hp : p.Prime) : thin p≤1 := by
  have a : (0:ℝ)< p := by exact_mod_cast hp.pos
  exact (div_le_iff₀ a).mpr (by linarith)

theorem mass_pos (hp : p.Prime) : 0< mass S p := by
  unfold mass
  split
  · exact thin_pos hp
  norm_num

theorem coeff_bounds (hp : p.Prime) :
    0< coeff S p ∧ coeff S p≤(p:ℝ)/(p-1) ∧ (p:ℝ)/(p-1)≤2 := by
  have a : (2:ℝ)≤ p := by exact_mod_cast hp.two_le
  have b : 0<(p:ℝ)-1 := by linarith
  have m : 1 ≤ (p:ℝ)/(p-1) := (le_div_iff₀ b).mpr (by linarith)
  have n : (p:ℝ)/(p-1) ≤ 2 := (div_le_iff₀ b).mpr (by linarith)
  unfold coeff
  split
  · exact ⟨thin_pos hp,(thin_le hp).trans m,n⟩
  exact ⟨by linarith,le_rfl,n⟩

theorem wave_abs (hp : p.Prime) (x : ℕ × ℕ) : |wave S p x| ≤ p := by
  obtain ⟨u,v,w⟩ := coeff_bounds S hp
  have a : (2:ℝ)≤ p := by exact_mod_cast hp.two_le
  have b : 0<(p:ℝ) := by linarith
  have m : 1/(p:ℝ) ≤ 1 := (div_le_iff₀ b).mpr (by linarith)
  have n : 0<1/(p:ℝ) := by positivity
  rw [wave,flag]
  split <;> rw [abs_le] <;> constructor <;> linarith

#print axioms wave_abs

end

end ThreeCubesResearch.Sieve
