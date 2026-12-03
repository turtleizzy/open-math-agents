import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Elementary input to Huxley's planar-curve bound on the unbounded
three-cube cusp. The rational-point counting theorem itself is external. -/
noncomputable section
namespace ThreeCubesResearch.OriginalCuspHuxley

def phase (c t : ℝ) : ℝ := Real.sqrt ((4*t^3-c)/3)

def slope (c t : ℝ) : ℝ := 2*t^2 / phase c t

def curvature (c t : ℝ) : ℝ := 4*t*(t^3-c)/(3*(phase c t)^3)

theorem phase_hasDerivAt {c t : ℝ} (h : 0 < 4*t^3-c) :
    HasDerivAt (phase c) (slope c t) t := by
  have hd : HasDerivAt (fun s : ℝ => (4*s^3-c)/3) (4*t^2) t := by
    apply (HasDerivAt.div_const (HasDerivAt.sub (((hasDerivAt_id t).pow 3).const_mul 4) (hasDerivAt_const t c)) 3).congr_deriv
    simp
    ring
  have hr : (4*t^3-c)/3 ≠ 0 := by positivity
  apply (hd.sqrt hr).congr_deriv
  unfold slope phase
  ring

theorem slope_hasDerivAt {c t : ℝ} (h : 0 < 4*t^3-c) :
    HasDerivAt (slope c) (curvature c t) t := by
  have hs : 0 < phase c t := Real.sqrt_pos.2 (by positivity)
  have hs2 : phase c t ^ 2 = (4*t^3-c)/3 := Real.sq_sqrt (by positivity)
  have ht : HasDerivAt (fun s : ℝ => 2*s^2) (4*t) t := by
    apply (((hasDerivAt_id t).pow 2).const_mul 2).congr_deriv
    simp
    ring
  apply (ht.fun_div (phase_hasDerivAt h) hs.ne').congr_deriv
  unfold slope curvature
  field_simp [hs.ne']
  linear_combination 12*t*hs2

theorem curvature_bounds {c t : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/8)
    (ht : 1 ≤ t) (ht' : t ≤ 2) :
    (1 : ℝ)/64 ≤ curvature c t ∧ curvature c t ≤ 22 := by
  have th : (1 : ℝ) ≤ t^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) ht 3
  have th' : t^3 ≤ 8 := by exact (pow_le_pow_left₀ (by linarith) ht' 3).trans_eq (by norm_num)
  have h : 0 ≤ (4*t^3-c)/3 := by linarith
  have hs0 : 0 ≤ phase c t := Real.sqrt_nonneg _
  have hs2 : phase c t ^ 2 = (4*t^3-c)/3 := Real.sq_sqrt h
  have hs : 1 ≤ phase c t := by nlinarith
  have hs' : phase c t ≤ 4 := by nlinarith
  have h3 : (1:ℝ) ≤ (phase c t)^3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hs 3
  have h3' : (phase c t)^3 ≤ 64 :=
    (pow_le_pow_left₀ hs0 hs' 3).trans_eq (by norm_num)
  have h1 : 1 * (7/8:ℝ) ≤ t*(t^3-c) :=
    mul_le_mul ht (by linarith) (by norm_num) (by linarith)
  have h2 : t*(t^3-c) ≤ 2*8 :=
    mul_le_mul ht' (by linarith) (by linarith) (by norm_num)
  unfold curvature
  have hpos : 0 < 3*(phase c t)^3 := by linarith
  constructor
  · apply (le_div_iff₀ hpos).2
    linarith
  · apply (div_le_iff₀ hpos).2
    linarith

end ThreeCubesResearch.OriginalCuspHuxley

#print axioms ThreeCubesResearch.OriginalCuspHuxley.phase_hasDerivAt
#print axioms ThreeCubesResearch.OriginalCuspHuxley.slope_hasDerivAt
#print axioms ThreeCubesResearch.OriginalCuspHuxley.curvature_bounds
