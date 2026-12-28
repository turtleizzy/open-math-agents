import Dec28SASpacing

/-! The final lattice defect is eventually nonzero and tends to zero. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology

namespace Escape

variable {n : ℤ} {l : Filter (Point n)} {x : ℝ} (e : Escape l x)
include e

theorem defect_scaled :
    Tendsto (fun w => w.defect/(w.K^21*w.y)) l (𝓝 (P₁ x)) := by
  have j := (e.mass_jet e.phase_jet).mul
    (((Jet.same (y:=Point.y) e.L_lim).mul e.R_jet).sq)
  have h := j.diff
  have h₁ :
      massLead x*(gamma x-2*q x/p x-1/(3*p x ^ 2))*(L x*c x)^2 +
      massLead x*(2*(L x*c x)*(0*c x+L x*f x)) = P₁ x := by
    unfold P₁ P₀ corr massLead
    field_simp [e.good.p_ne,e.good.c_ne]
    ring
  rw [h₁] at h
  refine h.congr' ?_
  filter_upwards with w
  unfold Point.defect
  rw [w.mass_R]
  unfold massLead P₀
  field_simp [w.K_ne,w.y_pos.ne']

theorem defect_lim : Tendsto Point.defect l (𝓝 0) := by
  have h := (e.y_scale_lim (by decide : 21 ≤ 21)).mul e.defect_scaled
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards with w
  rw [← mul_div_assoc,mul_div_cancel_left₀ _
    (mul_ne_zero (pow_ne_zero 21 w.K_ne) w.y_pos.ne')]

theorem impossible [l.NeBot] : False := by
  have h := e.defect_scaled.eventually_ne e.good.P₁_ne
  have hz := Grid.eventually_zero zero_lt_one Point.defect_grid e.defect_lim
  obtain ⟨w,h₁,h₂⟩ := (h.and hz).exists
  exact h₁ (by rw [h₂,zero_div])

#print axioms defect_scaled
#print axioms defect_lim
#print axioms impossible

end Escape
end ThreeCubesResearch.CubicBalance.SkewAlgebra
