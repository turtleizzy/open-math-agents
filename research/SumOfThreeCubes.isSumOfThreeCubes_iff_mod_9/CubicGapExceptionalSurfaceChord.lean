import CubicGapExceptionalNodalChord

/-! At an exceptional Pell level the exact residual cubic parameter is a
fixed linear function of the divided, quadratic-coefficient matrix entries. -/
namespace ThreeCubesResearch.CubicGapExceptionalSurfaceChord
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalNodalChord
variable {K : Type*} [Field K] [CharZero K]

theorem residual (a b c d k s t x y r g u v : K)
    (non : level a b c d k s t≠0)
    (eqn : k*polar a b c d s t x y=r^2*level a b c d k s t)
    (one : linear₁ a b c d k s t x y=g*u) (two : linear₂ a b c d k s t x y=g*v) :
    let m := product₁ k (x+r*s) (y+r*t) (x-r*s) (y-r*t)
    let l := product₂ (x+r*s) (y+r*t) (x-r*s) (y-r*t)
    residual₂ a b c d k m l*residual₁ a b c d k u v =
      residual₁ a b c d k m l*residual₂ a b c d k u v := by
  obtain ⟨hm,hl⟩ := product_coordinates a b c d k x y s t r
  dsimp only at hm hl ⊢
  have h0 : k*polar a b c d s t x y-level a b c d k s t*r^2=0 := by rw [eqn]; ring
  rw [h0,one,mul_zero,add_zero] at hm
  rw [h0,two,mul_zero,add_zero] at hl
  apply mul_left_cancel₀ non
  dsimp [product₁,product₂,residual₁,residual₂]
  linear_combination ((b*k+d)^2-k*(a*k+c)^2)*v*hm-((b*k+d)^2-k*(a*k+c)^2)*u*hl

theorem chord (n a b c d k s t x y r g u v : K) (O U V : Point K)
    (non : level a b c d k s t≠0)
    (eqn : k*polar a b c d s t x y=r^2*level a b c d k s t)
    (one : linear₁ a b c d k s t x y=g*u) (two : linear₂ a b c d k s t x y=g*v)
    (surface : ∀ i j : K, On n (point a b c d k O U V i j)) :
    let X := x+r*s
    let Y := y+r*t
    let S := x-r*s
    let T := y-r*t
    let z := residual₁ a b c d k u v
    let w := residual₂ a b c d k u v
    let W := point a b c d k O U V
    let d₀ := norm k X Y*norm k S T*bracket X Y S T
    let l := norm k z w*norm k S T*bracket z w S T
    let m := norm k X Y*norm k z w*bracket X Y z w
    l≠0 → m≠0 → ∀ i, l*CubicPath.chord n (W X Y) (W S T) i =
      d₀*mix n (W S T) (W X Y)*W z w i := by
  dsimp only
  intro ln mn
  apply chord_direction _ _ _ _ _ _ _ (surface ..) (surface ..) (surface ..) ln mn
  exact line a b c d k (x+r*s) (y+r*t) (x-r*s) (y-r*t)
    (residual₁ a b c d k u v) (residual₂ a b c d k u v) O U V
    (residual a b c d k s t x y r g u v non eqn one two)

#print axioms chord
end ThreeCubesResearch.CubicGapExceptionalSurfaceChord
