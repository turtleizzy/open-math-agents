import Dec30QCReturnLink

/-! The tangent quartic projected off the center has controlled ratios and contracts to the product of the two cubic moments. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

def term (A v : Vec) : Vec := fun i => 2*cube v*A i*v i-3*polar A v*v i^2

def normal (A v : Vec) : Vec := fun i => cube A*term A v i+3*polar A v^2*A i^2

theorem normal_dot (A v : Vec) (t : polar v A=0) :
    dot A (normal A v)=0 ∧ dot v (normal A v)= - (cube A*polar A v*cube v) := by
  have x : dot A (term A v)=2*cube v*polar v A-3*polar A v*polar A v := by
    simp only [dot,term,polar];ring
  have y : dot v (term A v)=2*cube v*polar A v-3*polar A v*cube v := by
    simp only [dot,term,polar,cube];ring
  have z (w : Vec) : dot w (normal A v)=cube A*dot w (term A v)+3*polar A v^2*polar w A := by
    simp only [dot,normal,polar];ring
  rw [z,z,x,y,t,show polar A A=cube A by unfold polar cube;ring]
  constructor <;> ring

structure Cone (α : Weights) (A v : Vec) : Prop where
  small : ∀ i, Bnd α 1 0 (A i)
  large : ∀ i, Bnd α 0 1 (v i)
  tangent : polar v A=0
  coeff : ∀ i, Link α 0 0 (normal A v i)

theorem Cone.top (h : Cone α A v) : Bnd α 5 0 (cube A) :=
  (((h.small 0).pow 3).add ((h.small 1).pow 3)).add ((h.small 2).pow 3)

theorem Cone.bottom (h : Cone α A v) : Bnd α 2 3 (cube v) :=
  (((h.large 0).pow 3).add ((h.large 1).pow 3)).add ((h.large 2).pow 3)

theorem Cone.mixed (h : Cone α A v) : Bnd α 3 2 (polar A v) :=
  (((h.small 0).mul ((h.large 0).pow 2)).add ((h.small 1).mul ((h.large 1).pow 2))).add
    ((h.small 2).mul ((h.large 2).pow 2))

theorem Cone.contract (h : Cone α A v) : Link α 2 1 (cube A*polar A v*cube v) := by
  rw [← neg_neg (cube A*polar A v*cube v),← (normal_dot A v h.tangent).2]
  exact (Link.add (Link.add ((h.coeff 0).left (h.large 0)) ((h.coeff 1).left (h.large 1)))
    ((h.coeff 2).left (h.large 2))).neg

#print axioms normal_dot
#print axioms Cone.contract

end
end Return

end ThreeCubesResearch.QC
