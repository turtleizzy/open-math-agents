import Dec30SieveMoments

/-! Multiplicative local factors for the second moment. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable (S : Finset ℕ)

def gap (p : ℕ) : ℝ := 1 / ((p:ℝ)*(p-1))

def price (p : ℕ) : ℝ := (1+gap p)/p

def takeWave (T : Finset ℕ) (p : ℕ) : Plane :=
  if p ∈ T then wave S p else 1

def pairWeight (T U : Finset ℕ) (p : ℕ) : Plane :=
  mask S p * takeWave S T p * takeWave S U p

theorem pair_cycle (T U : Finset ℕ) (p : ℕ) : Cycle p (pairWeight S T U p) := by
  have h (V : Finset ℕ) : Cycle p (takeWave S V p) := by
    unfold takeWave
    split
    · exact wave_cycle _ _
    exact Cycle.one _
  exact ((mask_cycle _ _).mul (h T)).mul (h U)

theorem price_pos (h : p.Prime) : 0< price p := by
  have b : (1:ℝ)< p := by exact_mod_cast h.one_lt
  unfold price gap
  positivity

variable [hp : Fact p.Prime]

theorem square_mean :
    0 ≤ mean p (mask S p * wave S p * wave S p) ∧
    mean p (mask S p * wave S p * wave S p) ≤ mass S p ^ 2 * price p := by
  constructor
  · unfold mean box
    apply div_nonneg _ (by positivity)
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    rw [Pi.mul_apply, Pi.mul_apply,mul_assoc,←sq]
    rcases mask_zero_one S p (a,b) with h|h <;> rw [h] <;> positivity
  have b : (1:ℝ)< p := by exact_mod_cast hp.out.one_lt
  have n : 0<(p:ℝ)-1 := by linarith
  have u : 0<(p:ℝ) := by linarith
  have t := (coeff_bounds S hp.out).2.1
  have w : coeff S p - 1/(p:ℝ) ≤ 1+gap p := by
    refine (sub_le_sub t (le_refl (1/(p:ℝ)))).trans ?_
    unfold gap
    exact le_of_eq (by field_simp; ring)
  rw [mean,square_box,price]
  calc
    _ = mass S p ^ 2 * ((coeff S p-1/(p:ℝ))/p) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right w u.le) (sq_nonneg _)

theorem mismatch {T U : Finset ℕ} (h : ¬ (p ∈ T ↔ p ∈ U)) :
    mean p (pairWeight S T U p)=0 := by
  by_cases i : p ∈ T <;> by_cases j : p ∈ U <;>
    simp_all [pairWeight,takeWave,zero_mean]

theorem diagonal (T : Finset ℕ) :
    0 ≤ mean p (pairWeight S T T p) ∧
    mean p (pairWeight S T T p) ≤ mass S p ^ 2 * (if p ∈ T then price p else 1) := by
  by_cases i : p ∈ T
  · simpa [pairWeight,takeWave,i] using (square_mean S (p:=p))
  simp [pairWeight,takeWave,i,mask_mean,sq_nonneg]

#print axioms mismatch
#print axioms diagonal

end

end ThreeCubesResearch.Sieve
