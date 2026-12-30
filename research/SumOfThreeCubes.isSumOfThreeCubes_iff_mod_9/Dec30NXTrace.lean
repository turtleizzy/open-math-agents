import Dec30NXInvariant

/-! Two integer identities in the pair sum and Z=cμ. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root

def curve (n q c Z : ℤ) :=
  16*(Z^5-14*n*c^3*Z^2+11*n*c*Z^3-n^2*c^4+18*n^2*c^2*Z)+
    q*(c^4*Z-c^2*Z^2-n*c^3)

structure Trace (n c Z t m₀ q : ℤ) : Prop where
  hc : 0<c
  nz : c ≤ Z^2
  control : |Z| * c ≤ 2*|n-t^3|
  first : 16*(m₀^3+14*n*t*m₀+15*n^2)=q*Z
  second : curve n q c Z=0

namespace Exact

variable {n B v u w t r q : ℤ}

theorem on_curve (h : Exact n B v u w t r)
    (eq : 16*(ch n u v r t+14*n*u)=B*q) :
    curve n q (B^2*v) (B*v*u)=0 := by
  have e : n+u^2*v-u*v*(B^3*v)-t^3=0 := by
    linear_combination h.level + u*v*h.sum
  unfold curve
  linear_combination B^5*v^3*(-16*h.third+t^3*eq+(224*n*u-B*q)*e)

theorem trace (h : Exact n B v u w t r) (hu : u ≠ 0) :
    ∃ q, Trace n (B^2*v) (B*v*u) t (m u v r t) q := by
  obtain ⟨q,eq⟩ := h.discrete
  have b := h.hb
  have f := h.hv
  have ge : B^3*v≤2*w := by have := h.sum; have := h.ord;omega
  have wp : 0<w := by
    have : 0<B^3*v := by positivity
    omega
  refine ⟨q,by positivity,?_,?_,?_,h.on_curve eq⟩
  · have e : 1 ≤ v*u^2 := by
      have : 0<v*u^2 := by positivity
      omega
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0≤B^2*v by positivity)]
  · rw [h.level,add_sub_cancel_left]
    simp only [abs_mul,abs_of_pos b,abs_of_pos f,abs_of_pos wp]
    nlinarith only [mul_le_mul_of_nonneg_left ge (show 0 ≤ v*|u| by positivity)]
  linear_combination 16*h.fourth + u*v*eq

#print axioms on_curve
#print axioms trace
end Exact
end Root

end ThreeCubesResearch.NX
