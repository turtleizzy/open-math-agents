import Dec26HQNormal

/-! If the linear term and the depressed constant are nonzero, the
level is a rational cube. The elimination uses two equations after
solving for the bottom two coefficients of the trace. -/
namespace ThreeCubesResearch.QuarticTrace

def top (a B c e : ℚ) : ℚ := (B^2+3)*(4*a*e^2+c^2)-8*c^2

set_option maxHeartbeats 2200000 in
theorem mixed_identity {a B c e l j m : ℚ} (h : Normal a B c e l j m)
    (he : e≠0) :
    B*(B^2+3)*e^2*(64*c^3*m-top a B c e ^ 3)=0 := by
  let D := B^2+3
  let L := 4*a*e^2+c^2
  let P := 8*e^4*c*D^2+6*L^2*(B^2-1)*D-3*L*c^2*(B^4+14*B^2+1)+12*D*c^4
  let Q := 2*L^2*D^2+L*c^2*(7*B^4-2*B^2-69)+(-24*B^2+56)*c^4
  have hl : l=(12*a*e^2+c^2-B^2*(4*a*e^2+c^2))/(8*e) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h.four
  have hj : j=(-B^3*e^3+6*B*a*c*e-3*B*c*l+9*B*e^3)/(6*e) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h.three
  linear_combination (norm := (rw [hj,hl]; unfold P Q D L top; field_simp; ring))
    -2*B*c*P*h.two+12*e*Q*h.one-16*B*D*e^2*c^3*h.zero

theorem mixed {a B c e l j m : ℚ} (h : Normal a B c e l j m)
    (he : e≠0) (hb : B≠0) (hc : c≠0) : ∃ w : ℚ, m=w^3 := by
  have h0 := mixed_identity h he
  have ha := (mul_eq_zero.mp h0).resolve_left (by positivity)
  refine ⟨top a B c e/(4*c),?_⟩
  field_simp
  linear_combination ha

#print axioms mixed
end ThreeCubesResearch.QuarticTrace
