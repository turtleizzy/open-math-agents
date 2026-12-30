import Dec30QCReturnDisc

/-! The scaled ratio is integral on each thirty-sixth power with controlled loss in the center height. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

def common (A : Vec) := factor A 0*factor A 1*factor A 2

theorem Cone.power (h : Cone α A v) (i : Fin 3) :
    Link α 170 32 (factor A i*v i^36) := by
  let t := 18*cube A^2*A i*Return.disc (cubes A)*v i
  have q : Link α 43 9 (t*polar A v^6) := by
    have c := Bnd.base α (show |(2:ℤ)| ≤ 1000 by decide)
    have w := h.sixth.mul (((c.mul (h.top.pow 2)).mul (h.small i)).mul (h.large i))
    rw [show t*polar A v^6=9*polar A v^6*Return.disc (cubes A)*(2*cube A^2*A i*v i) by
      unfold t;ring]
    exact w
  have k : Link α 31 3 (t*cube v^2) := by
    have c := Bnd.base α (show |(9:ℤ)| ≤ 1000 by decide)
    rw [show t*cube v^2=2*cube A^2*A i*cube v^2*v i*(9*Return.disc (cubes A)) by
      unfold t;ring]
    exact (h.square i).mul (c.mul h.disc)
  rw [show factor A i*v i^36=t*(Block.coeff A i*v i^5)^7 by unfold factor t;ring]
  exact (h.fifth i).seventh h.mixed h.bottom q k

theorem Cone.common (h : Cone α A v) (i : Fin 3) :
    Link α 472 32 (Return.common A*v i^36) := by
  have w (j k : Fin 3) : Link α 472 32 (factor A i*v i^36*(factor A j*factor A k)) :=
    (h.power i).mul ((h.price j).mul (h.price k))
  unfold Return.common
  rcases (show i=0 ∨ i=1 ∨ i=2 from (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i) with rfl|rfl|rfl
  · convert w 1 2 using 1
    ring
  · convert w 0 2 using 1
    ring
  · convert w 0 1 using 1
    ring

#print axioms Cone.power
#print axioms Cone.common

end
end Return

end ThreeCubesResearch.QC
