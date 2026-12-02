import HBMTranslatedHeckeLogWidthConstants

/-! Numerical contradiction for the four-character positivity argument
when the first two nonprincipal factors have zeros near one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePageConstants

theorem impossible {U A B C u a b c E : ℝ} (U0 : 0≤U) (A0 : 0≤A) (B0 : 0≤B) (C0 : 0≤C)
    (up : 0<u) (ap : 0<a) (bp : 0<b) (cp : 0<c) (e0 : 0≤E)
    (hu : U≤5*u) (ha : A≤(17/64)*(a*Real.exp E)) (hb : B≤(17/64)*(b*Real.exp E))
    (hc : C≤c*Real.exp E) (es : Real.exp (5*E)≤4/3) (low : u*a*b*c≤U*A*B*C) : False := by
  have right : U*A*B*C ≤ (5*u)*((17/64)*(a*Real.exp E))*((17/64)*(b*Real.exp E))*(c*Real.exp E) := by gcongr
  have e3 : Real.exp (3*E)≤4/3 := (Real.exp_le_exp.2 (by linarith)).trans es
  have eq : (5*u)*((17/64)*(a*Real.exp E))*((17/64)*(b*Real.exp E))*(c*Real.exp E)=
      u*a*b*c*((5*(17/64)^2)*Real.exp (3*E)) := by
    rw [show Real.exp (3*E)=(Real.exp E)^3 by simpa using Real.exp_nat_mul E 3];ring
  have strict : (5*(17/64)^2)*Real.exp (3*E)<1 := by nlinarith
  exact (not_lt_of_ge (low.trans (right.trans_eq eq))) (mul_lt_of_lt_one_right (by positivity) strict)

#print axioms impossible
end ThreeCubesResearch.HBMTranslatedHeckePageConstants
