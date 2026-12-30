import Mathlib

/-! Selected ingredients for the balanced row and column argument.
Analytic counting estimates and the existence theorem are on paper. -/

namespace ThreeCubesResearch.AGI.Balance
open Finset

set_option maxHeartbeats 1000000

section Cross

variable {K : Type*} [Field K]

def B (b c u : K) : K := 12*b*u^2+12*b^2*u+4*b^3-c^3

def H (n b c s : K) : K :=
  let r := c^3-4*b^3
  let C := 8*b^3+c^3
  let U := 12*b*n-b*r*s^3
  12*b*U^2-12*b^2*U*C*s^3-r*C^2*s^6

theorem atZero (n b c : K) : H n b c 0 = 1728*b^3*n^2 := by
  unfold H
  ring

theorem eliminate (n b c u s : K) (hs : s ≠ 0)
    (hΔ : 4*(n-u^3*s^3)-c^3*s^3=0) (hD : n=(u+b)^3*s^3) :
    B b c u=0 ∧ H n b c s=0 := by
  have hb : B b c u=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hs)
    unfold B
    linear_combination hΔ - 4*hD
  have hu : 12*b*n-b*(c^3-4*b^3)*s^3=(8*b^3+c^3)*s^3*(u+b) := by
    unfold B at hb
    linear_combination 12*b*hD + (u+2*b)*s^3*hb
  refine ⟨hb,?_⟩
  unfold H
  dsimp only
  rw [hu]
  unfold B at hb
  linear_combination (8*b^3+c^3)^2*s^6*hb

theorem sameRow (n c h u s : K) (hs : s ≠ 0)
    (hΔ : 4*(n-u^3*s^3)-c^3*s^3=0) (hF : 4*n-h^3*s^3=0) :
    4*u^3=h^3-c^3 := by
  apply mul_right_cancel₀ (pow_ne_zero 3 hs)
  linear_combination hF - hΔ

end Cross

section Means
variable {α : Type*}

theorem cauchy (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a)^2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f

/-- For each unit x, the number of hits g x in an interval is bounded
using the mean number of ordered pairs of distinct hits. -/
theorem pairMean (s : Finset α) (g : α → ℝ) (A : ℝ) (hA : 0≤A)
    (h : (∑ a ∈ s, g a*(g a-1)) ≤ (s.card : ℝ)*A) :
    (∑ a ∈ s, g a) ≤ (s.card : ℝ)*(1+Real.sqrt A) := by
  simp only [mul_sub,mul_one,←pow_two,Finset.sum_sub_distrib] at h
  have hh := cauchy s g
  have hsq := Real.sq_sqrt hA
  have hpos : 0 ≤ (s.card : ℝ) := by positivity
  have hu : (∑ a ∈ s, g a)^2 ≤ (s.card : ℝ)*((∑ a ∈ s, g a)+s.card*A) := by
    exact le_trans hh (mul_le_mul_of_nonneg_left (by linarith) hpos)
  by_contra! hgt
  have gt : (s.card : ℝ)*Real.sqrt A < (∑ a ∈ s, g a)-s.card := by linarith
  have gt2 := (sq_lt_sq₀ (by positivity) (le_trans (by positivity) gt.le)).mpr gt
  rw [mul_pow,hsq] at gt2
  nlinarith [mul_le_mul_of_nonneg_left (show (s.card : ℝ) ≤ ∑ a ∈ s, g a from
    by nlinarith [mul_nonneg hpos (Real.sqrt_nonneg A)]) hpos]

end Means

section LocalAverage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
open scoped ComplexConjugate

private theorem orth (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    {a b : K} (hne : a ≠ b) :
    ∑ x : K, (ψ (x*a)*conj (ψ (x*b))).re=0 := by
  rw [← Complex.re_sum]
  have heq : ∑ x : K, ψ (x*a)*conj (ψ (x*b))=0 := by
    simp_rw [←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,←sub_eq_add_neg,←mul_sub]
    rw [AddChar.sum_mulShift _ hψ,if_neg (sub_ne_zero.mpr hne)]
    simp
  rw [heq]
  rfl

/-- Mean absolute value over nonzero frequencies for three distinct roots. -/
theorem tripleMean (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (a b c : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ x ∈ (Finset.univ : Finset K).erase 0, ‖ψ (x*a)+ψ (x*b)+ψ (x*c)‖)
      ≤ ((Finset.univ : Finset K).erase 0).card * Real.sqrt 3 := by
  let g (x : K) := ‖ψ (x*a)+ψ (x*b)+ψ (x*c)‖
  have hf (x : K) : g x ^ 2 = 3 + 2*(ψ (x*a)*conj (ψ (x*b))).re +
      2*(ψ (x*a)*conj (ψ (x*c))).re + 2*(ψ (x*b)*conj (ψ (x*c))).re := by
    have h (v : K) : Complex.normSq (ψ v)=1 := by
      rw [← Complex.sq_norm,AddChar.norm_apply,one_pow]
    dsimp [g]
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_add,h,h,h,
      add_mul,Complex.add_re]
    ring
  have htotal : (∑ x, g x ^ 2)=3*(univ : Finset K).card := by
    simp_rw [hf,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [orth ψ hψ hab,orth ψ hψ hac,orth ψ hψ hbc]
    simp [mul_comm]
  let s := (Finset.univ : Finset K).erase 0
  have hzero : g 0 ^ 2=9 := by
    rw [hf]
    norm_num [AddChar.map_zero_eq_one]
  have hsize : (s.card : ℝ)+1=(univ : Finset K).card := by
    exact_mod_cast Finset.card_erase_add_one (mem_univ (0 : K))
  have hsq : ∑ x ∈ s, g x ^ 2 ≤ (s.card : ℝ)*3 := by
    change ∑ x ∈ (univ : Finset K).erase 0, g x ^ 2 ≤ _
    rw [Finset.sum_erase_eq_sub (mem_univ _),htotal,hzero]
    linarith
  change ∑ x ∈ s, g x ≤ (s.card : ℝ) * Real.sqrt 3
  have hg : ∀ x, 0 ≤ g x := fun x => norm_nonneg _
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun x _ => hg x)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine le_trans (cauchy s g) ?_
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0≤ (s.card : ℝ))]

end LocalAverage

theorem logs : 9/50 < Real.log 3 / 6 ∧ Real.log 3 / 2 < 3/5 := by
  have e₁ : Real.exp 1 < 11/4 := by linarith [Real.exp_one_lt_d9]
  have e₂ : 8/3 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hl : (27:ℝ) < 25*Real.log 3 := by
    rw [← Real.exp_lt_exp]
    calc
      Real.exp 27 = Real.exp 1 ^ 27 := by simp
      _ < (11/4 : ℝ)^27 := by gcongr
      _ < (3 : ℝ)^25 := by norm_num
      _ = Real.exp (25 * Real.log 3) := by
        simpa [Real.exp_log (by norm_num : (0 : ℝ)<3)] using
          (Real.exp_nat_mul (Real.log 3) 25).symm
  have hu : 5*Real.log 3 < (6:ℝ) := by
    rw [← Real.exp_lt_exp]
    calc
      Real.exp (5*Real.log 3) = 3^5 := by
        simpa [Real.exp_log (by norm_num : (0 : ℝ)<3)] using
          Real.exp_nat_mul (Real.log 3) 5
      _ < (8/3 : ℝ)^6 := by norm_num
      _ < Real.exp 1 ^ 6 := by gcongr
      _ = Real.exp 6 := by simp
  constructor <;> linarith

theorem margins : (1 : ℝ)/6+9/50>1/3 ∧ (1:ℝ)/6<9/50 ∧
    (1:ℝ)/20>2/50 ∧ (1:ℝ)/6 - Real.sqrt 3 / 18 > 1/20 ∧
    (5:ℝ)/8>3/5 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hh : Real.sqrt 3 < 2 := by nlinarith
  refine ⟨by norm_num,by norm_num,by norm_num,by linarith,by norm_num⟩

#print axioms atZero
#print axioms eliminate
#print axioms sameRow
#print axioms cauchy
#print axioms pairMean
#print axioms tripleMean
#print axioms logs
#print axioms margins

end ThreeCubesResearch.AGI.Balance
