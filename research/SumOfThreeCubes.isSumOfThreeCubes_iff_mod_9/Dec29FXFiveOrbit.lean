import Dec29FXFiveFiber

/-! The orbit, derivative and displacement computations in Dec29FXRecFive.md.
All computations here use kernel reduction. -/

namespace ThreeCubesResearch.FX.Rec

deriving instance DecidableEq for Point
deriving instance DecidableEq for Coef

namespace Five

variable {R : Type*} [CommRing R]

def translate (P H : Point R) (u : R) : Point R :=
  ⟨P.x+u*H.x,P.y+u*H.y,P.l+u*H.l⟩

def dstep (P H : Point R) : Point R :=
  let dz := P.l*H.y+H.l*P.y-2*P.x*H.x
  ⟨H.y, dz, H.l*(step P).y+P.l*dz-H.x*P.y^2-2*P.x*P.y*H.y⟩

theorem linearize (P H : Point R) (u : R) (h : u^2=0) :
    step (translate P H u)=translate (step P) (dstep P H) u := by
  apply Point.ext <;> simp only [step,Coef.step,dstep,translate,one_mul]
  · linear_combination (H.l*H.y-H.x^2)*h
  · linear_combination (P.l*(H.l*H.y-H.x^2) +
      H.l*(P.l*H.y + H.l*P.y - 2*P.x*H.x) -
      P.x*H.y^2 - 2*H.x*P.y*H.y +
      u*(H.l*(H.l*H.y-H.x^2) - H.x*H.y^2))*h

def tangent (k : ℕ) (P H : Point R) :=
  (fun t : Point R × Point R => (step t.1,dstep t.1 t.2))^[k] (P,H)

abbrev F5 := ZMod 5
def root : Point F5 := ⟨2,1,0⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 500000

theorem size : (step^[13]) root=root := by decide +kernel

theorem col1 : (tangent 13 root ⟨1,0,0⟩).2 = ⟨2,4,3⟩ := by decide +kernel
theorem col2 : (tangent 13 root ⟨0,1,0⟩).2 = ⟨4,1,3⟩ := by decide +kernel
theorem col3 : (tangent 13 root ⟨0,0,1⟩).2 = ⟨4,0,4⟩ := by decide +kernel

theorem displacement :
    ((step (R:=ZMod 25))^[13]) ⟨7,1,10⟩ = ⟨7,21,15⟩ := by decide +kernel

theorem displacement₂ :
    ((step (R:=ZMod 125))^[65]) ⟨7,1,85⟩ = ⟨7,101,110⟩ := by decide +kernel

#print axioms linearize
#print axioms size
#print axioms col1
#print axioms col2
#print axioms col3
#print axioms displacement
#print axioms displacement₂

end Five
end ThreeCubesResearch.FX.Rec
