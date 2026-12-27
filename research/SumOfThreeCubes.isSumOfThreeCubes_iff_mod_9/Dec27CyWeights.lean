import Dec27CyDet

/-! Weights with nonreal Fourier coefficient and a real cube root. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

open Filter Topology

def zeta : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def upper : ℝ := (9+Real.sqrt 93)/2
def lower : ℝ := (9-Real.sqrt 93)/2
def weight : ℂ := linear (-1) upper lower zeta

theorem zeta_eq : zeta^2+zeta+1=0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;> simp [pow_two,zeta] <;> linarith only [h]

theorem sums : 3*(-1:ℂ)+upper+lower=6 := by
  unfold upper lower
  push_cast
  ring

theorem product : (-1:ℂ)*upper*lower=3 := by
  have h : (↑(Real.sqrt 93):ℂ)^2=93 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤93)
  unfold upper lower
  push_cast
  linear_combination h/4

theorem opposite : (linear (-1) lower upper zeta).im = -weight.im := by
  simp [weight,linear,pow_two,zeta]
  ring

theorem im_weight : weight.im = Real.sqrt 93*Real.sqrt 3/2 := by
  simp [weight,linear,pow_two,zeta,upper,lower]
  ring

theorem im_ne : weight.im≠0 := by rw [im_weight];positivity

theorem real_cube (x : ℝ) : ∃ a : ℝ, a^3=x := by
  have ct : Continuous (fun a : ℝ => a^3) := by fun_prop
  have ht : Tendsto (fun a : ℝ => a^3) atTop atTop := tendsto_pow_atTop (by decide)
  have hb : Tendsto (fun a : ℝ => a^3) atBot atBot := by
    have j := tendsto_neg_atTop_atBot.comp (ht.comp tendsto_neg_atBot_atTop)
    exact j.congr (fun x => by simp only [Function.comp_apply]; ring)
  exact ct.surjective ht hb x

#print axioms zeta_eq
#print axioms im_ne

end
end ThreeCubesResearch.CycleMatrix
