import Dec28EBCoefficients
import Dec28EBRaw

namespace ThreeCubesResearch.QuadraticContact

variable {a b c p f g σ t u : ℚ}

theorem Response.resolve (h : Response 1 b c p f g σ) :
    ∃ t u : ℚ, b=σ+t*p^2 ∧ f=p*σ-t ∧ c= -p*t^2+p^2*u ∧ g= -p^2*t^2-u := by
  let t := p*σ-f
  have ef : f=p*σ-t := by unfold t;ring
  have eb : b=σ+t*p^2 := by
    rw [show t=p*σ-f from rfl]
    linear_combination h.five
  let u := -p^2*t^2-g
  have eg : g= -p^2*t^2-u := by unfold u;ring
  refine ⟨t,u,eb,ef,?_,eg⟩
  have j := h.four
  rw [eb,ef,eg] at j
  linear_combination j

def Param (p t u σ : ℚ) :=
  Response 1 (σ+t*p^2) (-p*t^2+p^2*u) p (p*σ-t) (-p^2*t^2-u) σ

theorem Param.shift (h : Param p t u σ) (np : p^3+1 ≠ 0) (nt : t≠0) :
    3*p*σ*t=6*p*u+(p^3-1)*t^2 := by
  apply mul_left_cancel₀ (mul_ne_zero nt np)
  linear_combination -h.three

theorem Param.tangent (h : Param p 0 u σ)
    (nl : (-p*0^2+p^2*u)^3+(-p^2*0^2-u)^3≠0) :
    σ=1 ∧ u*(p^3-1)=3*p := by
  have nz : u^2*(p^3+1)≠0 := by
    intro e
    apply nl
    linear_combination u*(p^3-1)*e
  have d : 3*p*u^2*(p^3+1)=(-p*0^2+p^2*u)^3+(-p^2*0^2-u)^3 := by
    linear_combination h.two
  have e : 3*p*u^2*(p^3+1)≠0 := d.symm ▸ nl
  constructor
  · apply mul_left_cancel₀ e
    linear_combination h.one-d
  apply mul_left_cancel₀ nz
  linear_combination -d

def off (p t u : ℚ) := p*u/t^2

theorem Param.sigma (h : Param p t u σ) (np : p^3+1 ≠ 0) (nt : t≠0) :
    3*p*σ=t*(6*off p t u+(p^3-1)) := by
  have j := h.shift np nt
  unfold off
  field_simp [nt]
  linear_combination j

theorem from_off (p t u : ℚ) (nt : t≠0) :
    t^2*off p t u=p*u := by unfold off;field_simp

#print axioms Response.resolve
#print axioms Param.sigma
#print axioms Param.tangent

end ThreeCubesResearch.QuadraticContact
