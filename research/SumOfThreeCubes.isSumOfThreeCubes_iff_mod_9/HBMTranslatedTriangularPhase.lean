import HBMTranslatedAngularOverlap

/-! Periodic triangular angular window on all of the real line. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedTriangularPhase
open Complex AddCircle HBMTranslatedAngularWindow HBMTranslatedAngularOverlap
open scoped ComplexConjugate

def distZ (a : ℝ) := min (Int.fract a) (1-Int.fract a)
def tent (δ a : ℝ) := max 0 (δ-distZ a)/δ

theorem fourier_reflect (a : AddCircle (1:ℝ)) (j : ℤ) :
    conj (fourier j (-a))=fourier j a := by
  simp only [fourier_apply,smul_neg,toCircle_neg,Circle.coe_inv_eq_conj,starRingEnd_self_apply]

theorem expansion {δ : ℝ} (dp : 0<δ) (half : δ≤1/2) (a : ℝ) :
    HasSum (fun j : ℤ => fourier j (a:AddCircle (1:ℝ))*(weight δ j:ℂ)) (tent δ a:ℂ) := by
  let r := Int.fract a
  have rn : 0≤r := Int.fract_nonneg a
  have r1 : r<1 := Int.fract_lt_one a
  have rc : (r:AddCircle (1:ℝ))=a := AddCircle.coe_fract a
  by_cases small : r≤1/2
  · have e := positive rn dp (by linarith : r+δ≤1)
    rw [rc] at e
    have he : distZ a=r := min_eq_left (by dsimp [r] at *;linarith)
    simpa [tent,he] using e
  · have e := positive (by linarith : 0≤1-r) dp (by linarith : 1-r+δ≤1)
    have he : distZ a=1-r := min_eq_right (by dsimp [r] at *;linarith)
    have ec : ((1-r:ℝ):AddCircle (1:ℝ))= -(a:AddCircle (1:ℝ)) := by
      rw [QuotientAddGroup.mk_sub,rc,coe_period,zero_sub]
    rw [ec] at e
    have hc := e.mapL (Complex.conjCLE : ℂ→L[ℝ]ℂ)
    change HasSum (fun j : ℤ => conj (fourier j (-(a:AddCircle (1:ℝ)))*(weight δ j:ℂ)))
      (conj ((max 0 (δ-(1-r)):ℝ)/δ:ℂ)) at hc
    simpa only [map_mul,fourier_reflect,conj_ofReal,
      map_div₀,tent,he,ofReal_div] using hc

#print axioms expansion
end ThreeCubesResearch.HBMTranslatedTriangularPhase
