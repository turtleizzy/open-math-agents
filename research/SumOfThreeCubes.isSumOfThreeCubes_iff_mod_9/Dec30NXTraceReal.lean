import Dec30NXSignal
import Dec30NXNoLimit

/-! Pass from integral traces to normalized real equations for the discrete coefficient. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root

open Runge

noncomputable def bot (n x w u : ℝ) := 1-x*w-n*w*u
noncomputable def top (n x w u : ℝ) :=
  16*(-x^4+14*n*x-11*n*x^2*w+n^2*u-18*n^2*w^2)

namespace Trace
variable {n c Z t m₀ q : ℤ}

theorem nonzero (h : Trace n c Z t m₀ q) : Z≠0 := by
  have := h.nz
  have := h.hc
  intro z
  subst Z
  norm_num at *
  omega

theorem real_curve (h : Trace n c Z t m₀ q) :
    16*((Z:ℝ)^5-14*n*(c:ℝ)^3*(Z:ℝ)^2+11*n*c*(Z:ℝ)^3-
      (n:ℝ)^2*(c:ℝ)^4+18*(n:ℝ)^2*(c:ℝ)^2*Z)+
    q*((c:ℝ)^4*Z-(c:ℝ)^2*(Z:ℝ)^2-n*(c:ℝ)^3)=0 := by
  have he := h.second
  unfold curve at he
  exact_mod_cast he

theorem surface (h : Trace n c Z t m₀ q) :
    F n ((q:ℝ)/16) (ratio Z c) (invC c)=0 := by
  have hp := h.hc
  unfold F a b d ratio invC
  field_simp
  linear_combination h.real_curve

theorem coefficient (h : Trace n c Z t m₀ q) :
    (q:ℝ)*bot n (ratio Z c) (invC c) (invC Z)=
    top n (ratio Z c) (invC c) (invC Z) := by
  have hp := h.hc
  have hz := h.nonzero
  unfold bot top ratio invC
  field_simp
  linear_combination h.real_curve

#print axioms surface
#print axioms coefficient
end Trace
end Root

end ThreeCubesResearch.NX
