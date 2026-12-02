import Mathlib.Tactic

/-! Two conic covers of a binary cubic chart with a common rational point
over infinity and prescribed square classes over each cubic root. -/
namespace ThreeCubesResearch.BiquadraticProjectedCover
variable {K : Type*} [Field K] [CharZero K]

def cubic (b c t : K) := t^3+b*t+c
def h (b s t : K) := t^2+s*t+(b-s^2)/2
def off (b c s : K) := ((b-s^2)/2)^2-2*c*s

theorem cubic_root_square (b c s θ : K) (root : cubic b c θ=0) :
    h b s θ^2=off b c s-cubic b c s*θ := by
  unfold h off cubic at *
  linear_combination (θ+2*s)*root

omit [CharZero K] in
theorem scale_pair (b c k : K) (good : b*k*(k+1)≠0) :
    let x := -c*(k^2+k+1)/(b*k*(k+1))
    cubic b c (k*x)=k^3*cubic b c x := by
  let x := -c*(k^2+k+1)/(b*k*(k+1))
  change cubic b c (k*x)=k^3*cubic b c x
  have line : x*(b*k*(k+1))= -c*(k^2+k+1) := div_mul_cancel₀ _ good
  unfold cubic
  linear_combination (1-k)*line

omit [CharZero K] in
theorem leading_square (D₁ D₂ w k f₁ f₂ : K) (d₁ : D₁≠0)
    (s : k=(D₂/D₁)*w^2) (f : f₁=k^3*f₂) :
    D₁*f₁=(k*w)^2*(D₂*f₂) := by
  rw [f,s]
  field_simp [d₁]

theorem parametrize (D₁ D₂ a₁ a₂ f₁ f₂ u s : K)
    (L : D₁*f₁=u^2*(D₂*f₂)) (L₂ : D₂*f₂≠0) (nu : u≠0) (ns : s≠0) :
    ∃ t z₁ z₂ : K, z₁^2 = D₁*(a₁-f₁*t) ∧ z₂^2 = D₂*(a₂-f₂*t) ∧
      z₁+u*z₂=s := by
  let c := D₁*a₁-u^2*D₂*a₂
  let z₁ := (s+c/s)/2
  let z₂ := (s-c/s)/(2*u)
  let t := (D₂*a₂-z₂^2)/(D₂*f₂)
  have one : z₁^2-u^2*z₂^2=c := by
    unfold z₁ z₂
    field_simp [nu,ns]
    ring
  have two : t*(D₂*f₂)=D₂*a₂-z₂^2 := div_mul_cancel₀ _ L₂
  refine ⟨t,z₁,z₂,?_,?_,?_⟩
  · unfold c at one
    linear_combination one + u^2*two+t*L
  · linear_combination two
  · unfold z₁ z₂
    field_simp [nu,ns]
    ring

theorem square_at_fiber (b c s θ d z : K) (root : cubic b c θ=0)
    (nz : h b s θ≠0) (fiber : z^2=d*(off b c s-cubic b c s*θ)) :
    ∃ q : K, q^2=d := by
  refine ⟨z/h b s θ,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ nz),cubic_root_square b c s θ root,fiber]

#print axioms cubic_root_square
#print axioms scale_pair
#print axioms leading_square
#print axioms parametrize
#print axioms square_at_fiber
end ThreeCubesResearch.BiquadraticProjectedCover
