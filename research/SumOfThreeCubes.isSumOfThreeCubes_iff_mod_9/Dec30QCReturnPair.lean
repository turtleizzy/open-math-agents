import Dec30QCReturnCombo

/-! Explicit coefficient heights for the first two moment identities. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

variable {v : ℤ}

structure Moments (α : Weights) (H a F x y z u v w : ℤ) : Prop where
  xh : Bnd α 1 0 x
  yh : Bnd α 1 0 y
  zh : Bnd α 1 0 z
  uh : Bnd α 0 1 u
  vh : Bnd α 0 1 v
  wh : Bnd α 0 1 w
  top : H=x^3+y^3+z^3
  mix : a=x*u^2+y*v^2+z*w^2
  low : F=u^3+v^3+w^3
  tan : u*x^2+v*y^2+w*z^2=0

theorem Moments.rotate (h : Moments α H a F x y z u v w) : Moments α H a F y z x v w u :=
  ⟨h.yh,h.zh,h.xh,h.vh,h.wh,h.uh,by rw [h.top];ring,by rw [h.mix];ring,by rw [h.low];ring,
    by linear_combination h.tan⟩

theorem Moments.high (h : Moments α H a F x y z u v w) : Bnd α 5 0 H := by
  rw [h.top]
  exact ((h.xh.pow 3).add (h.yh.pow 3)).add (h.zh.pow 3)

theorem Moments.product (h : Moments α H a F x y z u v w) :
    Combo α a F 4 0 (H*u*v*w) := by
  have c := (((h.xh.mul h.yh).mul h.wh).add ((h.xh.mul h.zh).mul h.vh)).add
    ((h.yh.mul h.zh).mul h.uh)
  refine ⟨-(x*y*w+x*z*v+y*z*u),x*y*z,c.neg,((h.xh.mul h.yh).mul h.zh).mono (by decide),?_⟩
  rw [h.top,h.mix,h.low]
  linear_combination (x*v*w+y*u*w+z*u*v)*h.tan

theorem Moments.pair (h : Moments α H a F x y z u v w) :
    Combo α a F 10 1 (H*(y^3+z^3)*(v*w)^2) := by
  have c := ((((h.high.mul h.vh).mul h.wh).mul h.yh).mul h.zh).neg
  have q := (((h.xh.mul h.yh).mul h.zh).mul h.uh).sub
    ((h.xh.pow 2).mul ((h.yh.mul h.wh).add (h.zh.mul h.vh)))
  rw [show H*(y^3+z^3)*(v*w)^2= -(H*v*w*y*z)*a+
    (x*y*z*u-x^2*(y*w+z*v))*(H*u*v*w) by
    rw [h.mix]
    linear_combination H*v*w*(y*w+z*v)*h.tan]
  exact (Combo.quad c).add (h.product.left q)

#print axioms Moments.product
#print axioms Moments.pair

end
end Return

end ThreeCubesResearch.QC
