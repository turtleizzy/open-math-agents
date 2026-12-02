import HBMTranslatedBilinear
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact finite Plancherel for an arbitrary complex array on the S-grid in
any finite dimension. This is the grid transform for perturbation estimates. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedGridParseval
open Finset AddChar ZMod ComplexConjugate
variable {S m : ℕ} [NeZero S]

abbrev Grid (S m : ℕ) := Fin m → ZMod S

def base (g x : Grid S m) : ℂ := ∏ i,stdAddChar (g i*x i)

theorem orthogonal (x y : Grid S m) :
    (∑ g,base g x*(starRingEnd ℂ) (base g y)) =
      if x=y then (S:ℂ)^m else 0 := by
  have ch : 0<ringChar (ZMod S) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos S
  have t (g a b : ZMod S) :
      stdAddChar (g*a)*(starRingEnd ℂ) (stdAddChar (g*b))=stdAddChar (g*(a-b)) := by
    rw [AddChar.starComp_apply ch,AddChar.inv_apply',← map_neg_eq_inv,←map_add_eq_mul]
    congr 1
    ring
  have eq (g : Grid S m) : base g x*(starRingEnd ℂ) (base g y) =
      ∏ i,stdAddChar (g i*(x i-y i)) := by
    simp only [base,map_prod,←prod_mul_distrib,t]
  simp_rw [eq]
  rw [← Fintype.prod_sum (fun i z => stdAddChar (z*(x i-y i)))]
  simp_rw [SplitPrimeFourier.orth,sub_eq_zero]
  by_cases e : x=y
  · simp [e]
  · rw [if_neg e]
    have diff : ∃ i,x i≠y i := by simpa [funext_iff] using e
    obtain ⟨i,hi⟩ := diff
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem parseval (a : Grid S m→ℂ) :
    (∑ g,‖∑ x,a x*base g x‖^2) = (S:ℝ)^m*∑ x,‖a x‖^2 := by
  let f (g : Grid S m) := ∑ x,a x*base g x
  have row (g : Grid S m) : f g*(starRingEnd ℂ) (f g) =
      ∑ x,∑ y,(a x*(starRingEnd ℂ) (a y))*(base g x*(starRingEnd ℂ) (base g y)) := by
    simp only [f,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  have e : (∑ g,f g*(starRingEnd ℂ) (f g)) = (S:ℂ)^m * ∑ x,a x*(starRingEnd ℂ) (a x) := by
    simp_rw [row]
    rw [sum_comm]
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp_rw [←mul_sum,orthogonal]
    simp [mul_ite,mul_comm]
  have re := congrArg Complex.re e
  simp only [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_sum,←Complex.ofReal_natCast,
    ←Complex.ofReal_mul,Complex.ofReal_re] at re
  exact re
#print axioms parseval
end ThreeCubesResearch.HBMTranslatedGridParseval
