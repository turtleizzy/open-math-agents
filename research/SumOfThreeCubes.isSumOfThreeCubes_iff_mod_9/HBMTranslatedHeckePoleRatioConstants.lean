import HBMTranslatedHeckeLogWidthConstants

/-! Numerical contradiction allowing logarithmic pole-correction
factors for both shifted real Euler products. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePoleRatioConstants
theorem contradiction {U u L l T t E : ℝ} (uu : 0≤U) (ll : 0≤L) (tt : 0≤T)
    (up : 0<u) (lp : 0<l) (tp : 0<t)
    (hu : U≤5*u) (hl : L≤((101/100)*(17/64))*(l*Real.exp E)) (ht : T≤(101/100)*(t*Real.exp E))
    (he : Real.exp (5*E)≤4/3) (anti : u^3*l^4*t≤U^3*L^4*T) : False := by
  have full : U^3*L^4*T≤(5*u)^3*(((101/100)*(17/64))*(l*Real.exp E))^4*((101/100)*(t*Real.exp E)) := by gcongr
  have eq : (5*u)^3*(((101/100)*(17/64))*(l*Real.exp E))^4*((101/100)*(t*Real.exp E))=
      u^3*l^4*t*(5^3*((101/100)*(17/64))^4*(101/100)*Real.exp (5*E)) := by
    rw [show Real.exp (5*E)=Real.exp E^5 by simpa using Real.exp_nat_mul E 5];ring
  rw [eq] at full
  have prod : 0<u^3*l^4*t := by positivity
  have c := (le_mul_iff_one_le_right prod).1 (anti.trans full)
  nlinarith

#print axioms contradiction
end ThreeCubesResearch.HBMTranslatedHeckePoleRatioConstants
