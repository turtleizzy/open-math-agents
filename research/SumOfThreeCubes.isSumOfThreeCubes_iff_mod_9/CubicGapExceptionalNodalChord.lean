import CubicGapExceptionalContraction
import TangentPencil

/-! The normalized chord on the nodal plane cubic and its image on the
three-cubes surface. -/
namespace ThreeCubesResearch.CubicGapExceptionalNodalChord
open CubicGapExceptionalContraction CubicPath
variable {K : Type*} [CommRing K]

def bracket (x y u v : K) := x*v-y*u
def norm (k x y : K) := x^2-k*y^2
def product₁ (k x y s t : K) := x*s+k*y*t
def product₂ (x y s t : K) := x*t+y*s
def residual₁ (a b c d k m l : K) := -((b*k+d)*m+k*(a*k+c)*l)
def residual₂ (a b c d k m l : K) := (a*k+c)*m+(b*k+d)*l

def point (a b c d k : K) (O U V : Point K) (x y : K) : Point K :=
  fun i => cubic a b c d x y*O i+norm k x y*(x*U i+y*V i)

theorem determinant (a b c d k x y s t z w : K) :
    let f := cubic a b c d
    let N := norm k
    let m := product₁ k x y s t
    let l := product₂ x y s t
    N x y*N s t*bracket x y s t*f z w -
      N z w*N s t*bracket z w s t*f x y -
      N x y*N z w*bracket x y z w*f s t =
      -(bracket x y s t*bracket s t z w*bracket z w x y)*
      (residual₂ a b c d k m l*z-residual₁ a b c d k m l*w) := by
  dsimp [cubic,norm,bracket,product₁,product₂,residual₁,residual₂]; ring

theorem line (a b c d k x y s t z w : K) (O U V : Point K)
    (col : residual₂ a b c d k (product₁ k x y s t) (product₂ x y s t)*z =
      residual₁ a b c d k (product₁ k x y s t) (product₂ x y s t)*w) :
    let W := point a b c d k O U V
    let D := norm k x y*norm k s t*bracket x y s t
    let u := norm k z w*norm k s t*bracket z w s t
    let v := norm k x y*norm k z w*bracket x y z w
    ∀ i, D*W z w i=u*W x y i+v*W s t i := by
  have h := determinant a b c d k x y s t z w
  dsimp only at h
  rw [sub_eq_zero.mpr col,mul_zero] at h
  dsimp only
  intro i
  dsimp only [point]
  unfold bracket at h ⊢
  linear_combination O i*h

theorem scaleOn (n e : K) (P : Point K) (h : On n P) : On n (scale e P) := by
  dsimp [On,scale] at h ⊢; linear_combination e^3*h

theorem expandOn (n u v : K) (P Q : Point K) (hp : On n P) (hq : On n Q) :
    TangentPencil.surface n (TangentPencil.lin u v P Q)=
    3*u*v*(u*mix n P Q+v*mix n Q P) := by
  dsimp [TangentPencil.surface,TangentPencil.lin,mix,On] at hp hq ⊢
  linear_combination u^3*hp+v^3*hq

theorem chord_direction {K : Type*} [Field K] [CharZero K] (n D u v : K) (P Q R : Point K)
    (hp : On n P) (hq : On n Q) (hr : On n R) (un : u≠0) (vn : v≠0)
    (relation : ∀ i, D*R i=u*P i+v*Q i) :
    ∀ i, u*chord n P Q i=D*mix n Q P*R i := by
  have eqn : TangentPencil.lin u v P Q=scale D R := funext fun i => (relation i).symm
  have sr := scaleOn n D R hr
  have ex := expandOn n u v P Q hp hq
  rw [eqn] at ex
  have sz : TangentPencil.surface n (scale D R)=0 := sub_eq_zero.mpr sr
  have cancel := (mul_eq_zero.mp (sz ▸ ex.symm)).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) un) vn)
  intro i
  dsimp [chord]
  linear_combination -mix n Q P*(relation i)-Q i*cancel

#print axioms determinant
#print axioms line
#print axioms chord_direction
end ThreeCubesResearch.CubicGapExceptionalNodalChord
