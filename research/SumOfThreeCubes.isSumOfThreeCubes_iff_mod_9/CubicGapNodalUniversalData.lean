import CubicGapExceptionalSurfaceChord

/-! Polynomial data for extending the residual-point law over all input pairs. -/
namespace ThreeCubesResearch.CubicGapNodalUniversalData
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalNodalChord
variable {K : Type*} [CommRing K]

def thirdX (a b c d k x y s t : K) := residual₁ a b c d k (product₁ k x y s t) (product₂ x y s t)
def thirdY (a b c d k x y s t : K) := residual₂ a b c d k (product₁ k x y s t) (product₂ x y s t)
def good (a b c d k x y s t : K) : K :=
  let z := thirdX a b c d k x y s t
  let w := thirdY a b c d k x y s t
  (norm k z w*norm k s t*bracket z w s t)*(norm k x y*norm k z w*bracket x y z w)
def minor (n a b c d k : K) (O U V : Point K) (x y s t : K) (i j : Fin 4) : K :=
  let W := point a b c d k O U V
  let R := W (thirdX a b c d k x y s t) (thirdY a b c d k x y s t)
  chord n (W x y) (W s t) i*R j-chord n (W x y) (W s t) j*R i

theorem map_good {T : Type*} [CommRing T] (f : K→+*T) (a b c d k x y s t : K) :
    f (good a b c d k x y s t)=good (f a) (f b) (f c) (f d) (f k) (f x) (f y) (f s) (f t) := by
  simp [good,thirdX,thirdY,CubicGapExceptionalNodalChord.norm,bracket,residual₁,residual₂,product₁,product₂]
theorem map_minor {T : Type*} [CommRing T] (f : K→+*T) (n a b c d k : K) (O U V : Point K)
    (x y s t : K) (i j : Fin 4) :
    f (minor n a b c d k O U V x y s t i j)=
      minor (f n) (f a) (f b) (f c) (f d) (f k) (f ∘ O) (f ∘ U) (f ∘ V)
      (f x) (f y) (f s) (f t) i j := by
  simp [minor,point,CubicGapExceptionalNodalChord.norm,cubic,chord,mix,thirdX,thirdY,residual₁,residual₂,product₁,product₂]

theorem generic_minor {K : Type*} [Field K] [CharZero K] (n a b c d k : K) (O U V : Point K)
    (surface : ∀ i j : K, On n (point a b c d k O U V i j)) (x y s t : K)
    (h : good a b c d k x y s t≠0) (i j : Fin 4) :
    minor n a b c d k O U V x y s t i j=0 := by
  let z := thirdX a b c d k x y s t
  let w := thirdY a b c d k x y s t
  let W := point a b c d k O U V
  let D := norm k x y*norm k s t*bracket x y s t
  let l := norm k z w*norm k s t*bracket z w s t
  let m := norm k x y*norm k z w*bracket x y z w
  change l*m≠0 at h
  obtain ⟨ln,mn⟩ := mul_ne_zero_iff.mp h
  have rel := line a b c d k x y s t z w O U V (mul_comm ..)
  have law := chord_direction n D l m (W x y) (W s t) (W z w)
    (surface ..) (surface ..) (surface ..) ln mn rel
  have small := law i
  have large := law j
  change chord n (W x y) (W s t) i*W z w j-chord n (W x y) (W s t) j*W z w i=0
  apply (mul_eq_zero.mp _).resolve_left ln
  linear_combination W z w j*small-W z w i*large

theorem exists_good {K : Type*} [Field K] (a b c d k : K)
    (kn : k≠0) (disc : (b*k+d)^2-k*(a*k+c)^2≠0) :
    ∃ x y s t : K, good a b c d k x y s t≠0 := by
  by_cases v : a*k+c=0
  · have un : b*k+d≠0 := by intro h; simp [v,h] at disc
    refine ⟨0,1,0,1,?_⟩
    simp [good,thirdX,thirdY,CubicGapExceptionalNodalChord.norm,bracket,residual₁,residual₂,product₁,product₂,v,kn,un]
  · refine ⟨1,0,1,0,?_⟩
    simp [good,thirdX,thirdY,CubicGapExceptionalNodalChord.norm,bracket,residual₁,residual₂,product₁,product₂,v,disc]
    constructor
    · constructor
      · intro h; apply disc; linear_combination h
      · intro h; apply v; linear_combination -h
    · intro h; apply disc; linear_combination h

#print axioms generic_minor
#print axioms exists_good
end ThreeCubesResearch.CubicGapNodalUniversalData
