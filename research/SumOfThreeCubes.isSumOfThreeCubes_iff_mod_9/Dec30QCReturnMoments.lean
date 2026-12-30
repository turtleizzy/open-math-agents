import Dec30QCReturnCone

/-! Two consequences of contraction control the square of the cubic and the scaled difference of coordinate squares. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

theorem Cone.square (h : Cone α A v) (i : Fin 3) :
    Link α 10 3 (2*cube A^2*A i*cube v^2*v i) := by
  have c := Bnd.base α (show |(3:ℤ)| ≤ 1000 by decide)
  rw [show 2*cube A^2*A i*cube v^2*v i=
    cube A*cube v*normal A v i+
      (3*cube A*v i^2-3*polar A v*A i^2)*(cube A*polar A v*cube v) by
    unfold normal term;ring]
  exact ((h.coeff i).left (h.top.mul h.bottom)).add
    (h.contract.left (((c.mul h.top).mul ((h.large i).pow 2)).sub
      ((c.mul h.mixed).mul ((h.small i).pow 2))))

theorem Cone.difference (h : Cone α A v) (i : Fin 3) :
    Link α 5 2 (3*polar A v^2*(cube A*v i^2-polar A v*A i^2)) := by
  have c := Bnd.base α (show |(2:ℤ)| ≤ 1000 by decide)
  rw [show 3*polar A v^2*(cube A*v i^2-polar A v*A i^2)=
    2*A i*v i*(cube A*polar A v*cube v)-polar A v*normal A v i by unfold normal term;ring]
  exact (h.contract.left ((c.mul (h.small i)).mul (h.large i))).sub ((h.coeff i).left h.mixed)

def weighted (A v : Vec) (i : Fin 3) := 3*polar A v^2*cube A*(A i^2*v i)^2
def fixed (A v : Vec) (i : Fin 3) := 3*polar A v^3*(A i^3)^2

theorem Cone.weighted (h : Cone α A v) (i : Fin 3) :
    Bnd α 16 6 (weighted A v i) := by
  have c := Bnd.base α (show |(3:ℤ)| ≤ 1000 by decide)
  exact ((c.mul (h.mixed.pow 2)).mul h.top).mul
    ((((h.small i).pow 2).mul (h.large i)).pow 2)

theorem Cone.fixed (h : Cone α A v) (i : Fin 3) :
    Bnd α 16 6 (fixed A v i) := by
  have c := Bnd.base α (show |(3:ℤ)| ≤ 1000 by decide)
  exact (c.mul (h.mixed.pow 3)).mul (((h.small i).pow 3).pow 2)

theorem Cone.compare (h : Cone α A v) (i : Fin 3) :
    Link α 9 2 (Return.weighted A v i-Return.fixed A v i) := by
  rw [show Return.weighted A v i-Return.fixed A v i=
    3*polar A v^2*(cube A*v i^2-polar A v*A i^2)*A i^4 by
    unfold Return.weighted Return.fixed;ring]
  exact (h.difference i).mul ((h.small i).pow 4)

#print axioms Cone.square
#print axioms Cone.compare

end
end Return

end ThreeCubesResearch.QC
