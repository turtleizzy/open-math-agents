import Mathlib.Tactic

/-! Algebra in the two local tests for a cubic polynomial coordinate.
The field and valuation arguments remain on paper. -/
namespace ThreeCubesResearch.RaySufficiency.CubicArithmetic

variable {K : Type*} [Field K]

theorem good_model {x y a b : K} (h : y^2=x^3-a^3)
    (hb : b^4=3*a^2) :
    y^2=(x-a)^3+3*a*(x-a)^2+b^4*(x-a) := by
  rw [hb]
  linear_combination h

theorem descending_square {U V : K} (hv : V≠0) (h : U^3=1-V^6) :
    (1/V^3)^2=(U/V^2)^3+1 := by
  field_simp
  linear_combination -h

theorem two_noncube {r : ZMod 19} : r^3≠2 := by
  exact (by decide : ∀ s : ZMod 19, s^3≠2) r

theorem conjugate_ratio {θ ω n : K} (hn : θ^3=n) (hw : ω^2+ω+1=0)
    (T b₀ b₁ b₂ : K) :
    let u := b₁*θ+b₂*θ^2
    let V := T-(b₀+u)
    V*(T-(b₀+b₁*ω*θ+b₂*ω^2*θ^2))*(T-(b₀+b₁*ω^2*θ+b₂*ω*θ^2)) =
      V^3+3*u*V^2+3*(u^2-n*b₁*b₂)*V := by
  dsimp only
  let q := b₁*θ
  let s := b₂*θ^2
  let v := T-(b₀+(q+s))
  have he : n*b₁*b₂=q*s := by unfold q s;rw [←hn];ring
  rw [he]
  have h₁ : T-(b₀+b₁*ω*θ+b₂*ω^2*θ^2)=v+q*(1-ω)+s*(1-ω^2) := by
    unfold v q s;ring
  have h₂ : T-(b₀+b₁*ω^2*θ+b₂*ω*θ^2)=v+q*(1-ω^2)+s*(1-ω) := by
    unfold v q s;ring
  rw [h₁,h₂]
  change v*(v+q*(1-ω)+s*(1-ω^2))*(v+q*(1-ω^2)+s*(1-ω)) =
    v^3+3*(q+s)*v^2+3*((q+s)^2-q*s)*v
  have hr : ω^2= -ω-1 := by linear_combination hw
  rw [hr]
  linear_combination -v*(q-s)^2*hw

theorem product_odd {θ ω n : K} (hn : θ^3=n) (hw : ω^2+ω+1=0)
    (b₀ b₁ b₂ : K) :
    let u := b₁*θ+b₂*θ^2
    let T := b₀+u
    3*T*(2*T+b₀+b₁*ω*θ+b₂*ω^2*θ^2)*(2*T+b₀+b₁*ω^2*θ+b₂*ω*θ^2) =
      27*T^3-27*T^2*u+9*T*(u^2-n*b₁*b₂) := by
  dsimp only
  linear_combination -conjugate_ratio hn hw (-2*(b₀+(b₁*θ+b₂*θ^2))) b₀ b₁ b₂

#print axioms good_model
#print axioms descending_square
#print axioms two_noncube
#print axioms conjugate_ratio
#print axioms product_odd
end ThreeCubesResearch.RaySufficiency.CubicArithmetic
