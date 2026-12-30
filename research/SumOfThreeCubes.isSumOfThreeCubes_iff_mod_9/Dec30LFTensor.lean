import Dec30LFCurve

/-! Tensoring the three cyclic weights and summing their second differences. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

def delta (q : ℕ) (i : Fin 3) : Point q := Pi.single i 1

def base (r : ℤ) (v : Point q) : ℝ := ∏ i, bump r (v i)

def part (r : ℤ) (v : Point q) (i : Fin 3) :=
  adjust r (v i) * ∏ j ∈ univ.erase i, bump r (v j)

def weight (r : ℤ) (v : Point q) := base r v + ∑ i, part r v i

def Within (r : ℤ) (v : Point q) := ∀ i, |(v i).valMinAbs| ≤ r

omit [NeZero q] in
theorem base_nn (r : ℤ) (v : Point q) : 0 ≤ base r v :=
  prod_nonneg fun _ _ => bump_nn r _

omit [NeZero q] in
theorem base_pos (p : 0 < r) : 0 < base r (0 : Point q) :=
  prod_pos fun _ _ => bump_pos p

omit [NeZero q] in
theorem base_support (p : 0 < r) (h : base r v ≠ 0) : Within r v := by
  intro i
  exact (bump_support p (show bump r (v i) ≠ 0 from fun e =>
    h (prod_eq_zero (mem_univ i) e))).le

theorem weight_ge (p : 0 < r) (v : Point q) : base r v ≤ weight r v :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (adjust_nn p _) (prod_nonneg fun _ _ => bump_nn r _))

theorem weight_support (p : 0 < r) (h : weight r v ≠ 0) : Within r v := by
  by_cases b : base r v = 0
  · rw [weight,b,zero_add] at h
    obtain ⟨i,_,t⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨l,s⟩ := mul_ne_zero_iff.mp (show adjust r (v i) *
      (∏ j ∈ univ.erase i, bump r (v j)) ≠ 0 from t)
    intro j
    by_cases y : j = i
    · rw [y];exact adjust_support p l
    have a := mem_erase.mpr ⟨y,mem_univ j⟩
    exact (bump_support p (show bump r (v j) ≠ 0 from fun e => s (prod_eq_zero a e))).le
  exact base_support p b

omit [NeZero q] in
theorem part_eq (r : ℤ) (v : Point q) (i : Fin 3) :
    part r v i = 4*base r v +
      (r:ℝ)^2*(base r (v+delta q i)+base r (v-delta q i)-2*base r v) := by
  let A := ∏ j ∈ univ.erase i, bump r (v j)
  have b : base r v = bump r (v i)*A :=
    (mul_prod_erase univ (fun j => bump r (v j)) (mem_univ i)).symm
  have u : base r (v+delta q i) = bump r (v i+1)*A := by
    rw [base,← mul_prod_erase _ _ (mem_univ i)]
    have t : (v+delta q i) i = v i+1 := by simp [delta]
    rw [t]
    congr 1
    exact prod_congr rfl fun j h => by simp [delta,Pi.single_eq_of_ne (mem_erase.mp h).1]
  have w : base r (v-delta q i) = bump r (v i-1)*A := by
    rw [base,← mul_prod_erase _ _ (mem_univ i)]
    have t : (v-delta q i) i = v i-1 := by simp [delta]
    rw [t]
    congr 1
    exact prod_congr rfl fun j h => by simp [delta,Pi.single_eq_of_ne (mem_erase.mp h).1]
  change adjust r (v i)*A = _
  rw [u,w,b,adjust]
  ring

#print axioms weight_ge
#print axioms weight_support
#print axioms part_eq

end
end ThreeCubesResearch.LF
