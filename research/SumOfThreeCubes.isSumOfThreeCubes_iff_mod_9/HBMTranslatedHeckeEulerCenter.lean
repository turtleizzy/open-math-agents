import HBMTranslatedHeckeLineNonvanishing
import HBMTranslatedHeckeStripGrowth

/-! At the centers Re(s)=5/4 of the Jensen disks, the Euler product
has a fixed uniform positive lower bound for all finite-ray twists and
heights. This uses only absolute convergence and the 3-4-1 inequality. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeEulerCenter
open NumberField Complex HBMTranslatedIdealCounting HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckePositivity HBMTranslatedHeckePoleBound
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def center (y : ℝ) : ℂ := 5/4+I*y

def zetaCap (K : Type*) [Field K] [NumberField K] :=
  max 1 (∑' I : NZ K,(norm K I:ℝ)^(-(5/4:ℝ)))

theorem lower (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K))
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (y : ℝ) :
    (zetaCap K)⁻¹≤‖global Q ν (center y)‖ := by
  let Z := zetaCap K
  have Z1 : 1≤Z := le_max_left _ _
  have Zp : 0<Z := zero_lt_one.trans_le Z1
  let x : ℝ := 5/4
  have xp : 1<x := by norm_num [x]
  have ce : ((x:ℂ)+I*y).re=x := by simp
  have cc : ((x:ℂ)+2*I*y).re=x := by simp
  let U := ‖productValue (imprimitive Q 1) x‖
  let T := ‖productValue (imprimitive Q (ν^2)) (x+2*I*y)‖
  let L := ‖productValue (imprimitive Q ν) (x+I*y)‖
  have ub : U≤Z := (product_le _ (omitted_norm Q 1) (s:=(x:ℂ)) xp).trans (le_max_right _ _)
  have tb : T≤Z := by
    have h := product_le _ (omitted_norm Q (ν^2)) (s:=(x+2*I*y)) (by rw [cc];exact xp)
    rw [cc] at h;exact h.trans (le_max_right _ _)
  have lb := product_three Q ν xp y
  rw [norm_mul,norm_mul,norm_pow,norm_pow] at lb
  change 1≤U^3*L^4*T at lb
  have up : 0≤U := norm_nonneg _
  have lp : 0≤L := norm_nonneg _
  have tp : 0≤T := norm_nonneg _
  have b : 1≤(Z*L)^4 := calc
    _ ≤ U^3*L^4*T := lb
    _ ≤ Z^3*L^4*Z := by gcongr
    _ = _ := by ring
  have one : 1≤Z*L := by
    by_contra! bad
    exact (not_lt_of_ge b) (pow_lt_one₀ (mul_nonneg Zp.le lp) bad (by norm_num))
  rw [euler deg Q ν _ (by norm_num [center])]
  rw [show center y=(x:ℂ)+I*y by norm_num [center,x]]
  change Z⁻¹≤L
  rw [←one_div,div_le_iff₀ Zp,mul_comm];exact one

#print axioms lower
end ThreeCubesResearch.HBMTranslatedHeckeEulerCenter
