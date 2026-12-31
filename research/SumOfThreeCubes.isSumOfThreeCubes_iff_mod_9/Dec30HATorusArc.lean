import Dec30HATorusCount

/-! A geometric sum detects a short integer residue, with an explicit constant. -/
namespace ThreeCubesResearch.HA.Torus

open Finset AddChar ZMod
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {B M H L K t m i j N d r a b : ℕ}

variable [NeZero B]

def wave (B : ℕ) [NeZero B] (a : ℤ) := stdAddChar (a:ZMod B)
def rem (B : ℕ) [NeZero B] (a : ℤ) := (a:ZMod B).valMinAbs

theorem wave_add (B : ℕ) [NeZero B] (x y : ℤ) : wave B (x+y) = wave B x * wave B y := by
  simp only [wave,Int.cast_add,map_add_eq_mul]

theorem wave_zero (B : ℕ) [NeZero B] : wave B 0 = 1 := by simp [wave]

theorem wave_norm (B : ℕ) [NeZero B] (a : ℤ) : ‖wave B a‖ = 1 := AddChar.norm_apply ..

theorem wave_sum {ι : Type} (B : ℕ) [NeZero B] (f : ι → ℤ) (s : Finset ι) :
    wave B (∑ i ∈ s,f i) = ∏ i ∈ s,wave B (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [wave_zero]
  | @insert i s h ih => simp only [sum_insert h,prod_insert h,wave_add,ih]

theorem rem_dvd (B : ℕ) [NeZero B] (a : ℤ) : (B:ℤ) ∣ rem B a - a := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,rem,ZMod.coe_valMinAbs,sub_self]

theorem wave_arc (B : ℕ) [NeZero B] (a : ℤ) :
    4*|(rem B a:ℝ)| ≤ ‖wave B a-1‖*B := by
  have t : ‖wave B a-1‖^2=LF.penalty (a:ZMod B) := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,wave_norm]
    simp [LF.penalty,wave]
    ring
  have z : (4*|(rem B a:ℝ)|)^2 ≤ (‖wave B a-1‖*B)^2 := by
    rw [mul_pow,mul_pow,t,sq_abs]
    norm_num
    exact LF.penalty_bound _
  exact le_of_sq_le_sq z (by positivity)

def run (B L : ℕ) [NeZero B] (a : ℤ) := ∑ j ∈ range L, wave B (j*a)

theorem run_le (B L : ℕ) [NeZero B] (a : ℤ) : ‖run B L a‖ ≤ (L:ℝ) := by
  exact (norm_sum_le _ _).trans (by simp [wave_norm])

theorem run_bound (B L : ℕ) [NeZero B] (a : ℤ) :
    ‖run B L a‖* (2*|(rem B a:ℝ)|) ≤ (B:ℝ) := by
  have eq : run B L a * (wave B a-1) = wave B (L*a)-1 := by
    unfold run
    rw [sum_mul]
    have h (j : ℕ) : wave B (j*a)*(wave B a-1) = wave B ((j+1:ℕ)*a)-wave B (j*a) := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,wave_add,mul_sub,mul_one]
    simp_rw [h]
    simpa [wave_zero] using sum_range_sub (fun j : ℕ => wave B (j*a)) L
  have c : ‖run B L a‖*‖wave B a-1‖ ≤ 2 := by
    rw [←norm_mul,eq]
    exact (norm_sub_le _ _).trans (by simp [wave_norm];norm_num)
  have u := mul_le_mul_of_nonneg_left (wave_arc B a) (norm_nonneg (run B L a))
  linarith only [u,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg B : (0:ℝ)≤B)]

#print axioms run_bound

end
end ThreeCubesResearch.HA.Torus
