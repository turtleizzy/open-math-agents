import Dec29FiniteDiffBase

/-! A linear progression in the normalized residual, with a quadratic last step. -/
namespace ThreeCubesResearch.FiniteDiff

variable {m c U g r v B P Q t u : ℤ}

def mid (c r v P u : ℤ) := r+c^2*P^2*(v+P^2*u)
def last (c r v P u : ℤ) := c*r-2*P^2*(v+P^2*u)

theorem exchange (he : 3*U=2+c^3) (hg : 3*g=c^6-4)
    (hm : m = U*r^3 + 6*c*U*r*P^4*v^2 + 2*g*P^6*v^3 + P^6*B)
    (hp : Q ∣ P^2) (hw : Q ∣ B-12*c*U*r*v*u-2*r*t^2) :
    let a := mid c r v P u
    let z := last c r v P u
    3*P^6*Q ∣ 3*m-((a+P^3*t)^3+(a-P^3*t)^3+z^3) := by
  let V := v+P^2*u
  let R := 6*c*U*r*u^2+2*g*u*(V^2+V*v+v^2)+2*c^2*V*t^2
  obtain ⟨l,hl⟩ := hp
  obtain ⟨w,hw⟩ := hw
  have hh : B-12*c*U*r*v*u-2*r*t^2-P^2*R = Q*(w-l*R) := by
    linear_combination hw-R*hl
  have e : m - (U*r^3 + 6*c*U*r*P^4*V^2 + 2*g*P^6*V^3 +
      2*P^6*(r+c^2*P^2*V)*t^2) = P^6*(Q*(w-l*R)) := by
    rw [←hh,hm]
    unfold R V
    ring
  refine ⟨w-l*R,?_⟩
  rw [mul_assoc (3*P^6) Q]
  change 3*m-((r+c^2*P^2*V+P^3*t)^3+(r+c^2*P^2*V-P^3*t)^3+(c*r-2*P^2*V)^3) =
    3*P^6*(Q*(w-l*R))
  linear_combination 3*e + (r^3+6*c*r*P^4*V^2)*he + 2*P^6*V^3*hg

theorem exchange_unit (hr : Stationary.UnitOne r) (hp : (3:ℤ) ∣ P)
    (c v u : ℤ) : Stationary.UnitOne (mid c r v P u) := by
  unfold Stationary.UnitOne mid
  rw [add_sub_right_comm]
  exact dvd_add hr (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow hp (by decide : 2 ≠ 0)) _) _)

#print axioms exchange
#print axioms exchange_unit

end ThreeCubesResearch.FiniteDiff
