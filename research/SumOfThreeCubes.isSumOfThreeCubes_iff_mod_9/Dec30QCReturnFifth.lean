import Dec30QCReturnPair

/-! At each coordinate the fifth power has coefficients of bounded bidegree in the two moments. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

theorem Moments.fifth {v : ℤ} (h : Moments α H a F x y z u v w) :
    Combo α a F 16 2 (H*(H-y^3)*(H-z^3)*u^5) := by
  have c := (h.zh.pow 3).add (h.xh.pow 3)
  have d := (h.xh.pow 3).add (h.yh.pow 3)
  have b := ((h.high.mul c).mul d).mul (h.uh.pow 2)
  rw [show H*(H-y^3)*(H-z^3)*u^5=
    H*(z^3+x^3)*(x^3+y^3)*u^2*F-
    (x^3+y^3)*w*(H*(z^3+x^3)*(w*u)^2)-
    (z^3+x^3)*v*(H*(x^3+y^3)*(u*v)^2) by rw [h.top,h.low];ring]
  exact ((Combo.cubic b).sub (h.rotate.pair.left (d.mul h.wh))).sub
    (h.rotate.rotate.pair.left (c.mul h.vh))

theorem Cone.moments (h : Cone α A v) (i : Fin 3) :
    Moments α (cube A) (polar A v) (cube v) (A i) (A (i+1)) (A (i+2)) (v i) (v (i+1)) (v (i+2)) := by
  have m : Moments α (cube A) (polar A v) (cube v) (A 0) (A 1) (A 2) (v 0) (v 1) (v 2) :=
    ⟨h.small 0,h.small 1,h.small 2,h.large 0,h.large 1,h.large 2,rfl,rfl,rfl,h.tangent⟩
  fin_cases i
  · exact m
  · exact m.rotate
  · exact m.rotate.rotate

theorem Cone.fifth (h : Cone α A v) (i : Fin 3) :
    Combo α (polar A v) (cube v) 16 2 (Block.coeff A i*v i^5) := (h.moments i).fifth

#print axioms Cone.fifth

end
end Return

end ThreeCubesResearch.QC
