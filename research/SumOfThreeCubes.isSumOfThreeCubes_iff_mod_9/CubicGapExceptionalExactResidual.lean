import CubicGapNodalUniversalChord

/-! The divided matrix pair represents the *actual* ordinary surface chord
without restrictions on whether the residual point is tangent at an endpoint. -/
namespace ThreeCubesResearch.CubicGapExceptionalExactResidual
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalNodalChord
open CubicGapNodalUniversalData CubicGapNodalUniversalChord

theorem scalePoint {K : Type*} [CommRing K] (a b c d k : K) (O U V : Point K) (h x y : K) (i : Fin 4) :
    point a b c d k O U V (h*x) (h*y) i=h^3*point a b c d k O U V x y i := by
  dsimp [point,cubic,CubicGapExceptionalNodalChord.norm]; ring

theorem proportional {K : Type*} [Field K] [CharZero K] (n a b c d k s t x y r g u v : K) (O U V : Point K)
    (kn : k≠0) (disc : (b*k+d)^2-k*(a*k+c)^2≠0) (non : level a b c d k s t≠0)
    (eqn : k*polar a b c d s t x y=r^2*level a b c d k s t)
    (one : linear₁ a b c d k s t x y=g*u) (two : linear₂ a b c d k s t x y=g*v)
    (regular : (s*x-k*t*y)*g≠0)
    (surface : ∀ i j : K, On n (point a b c d k O U V i j)) (i j : Fin 4) :
    let W := point a b c d k O U V
    let P := W (x+r*s) (y+r*t)
    let Q := W (x-r*s) (y-r*t)
    let R := W (residual₁ a b c d k u v) (residual₂ a b c d k u v)
    CubicPath.chord n P Q i*R j=CubicPath.chord n P Q j*R i := by
  let C := level a b c d k s t
  let h := (s*x-k*t*y)*g/C
  let m := product₁ k (x+r*s) (y+r*t) (x-r*s) (y-r*t)
  let l := product₂ (x+r*s) (y+r*t) (x-r*s) (y-r*t)
  have hn : h≠0 := div_ne_zero regular non
  obtain ⟨hm,hl⟩ := product_coordinates a b c d k x y s t r
  try dsimp only at hm hl
  have e0 : k*polar a b c d s t x y-level a b c d k s t*r^2=0 := by rw [eqn]; ring
  rw [e0,one,mul_zero,add_zero] at hm
  rw [e0,two,mul_zero,add_zero] at hl
  have mm : m=h*u := by dsimp [m,h,C,product₁]; field_simp; linear_combination hm
  have ll : l=h*v := by dsimp [l,h,C,product₂]; field_simp; linear_combination hl
  have z : thirdX a b c d k (x+r*s) (y+r*t) (x-r*s) (y-r*t)=h*residual₁ a b c d k u v := by
    change residual₁ a b c d k m l=_
    rw [mm,ll]; dsimp [residual₁]; ring
  have w : thirdY a b c d k (x+r*s) (y+r*t) (x-r*s) (y-r*t)=h*residual₂ a b c d k u v := by
    change residual₂ a b c d k m l=_
    rw [mm,ll]; dsimp [residual₂]; ring
  have law := all_pairs n a b c d k O U V kn disc surface (x+r*s) (y+r*t) (x-r*s) (y-r*t) i j
  dsimp only [minor] at law
  rw [z,w,scalePoint,scalePoint] at law
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 3 hn)
  linear_combination law

#print axioms proportional
end ThreeCubesResearch.CubicGapExceptionalExactResidual
