import Dec30NXSolidDatum

/-! An integral change of variables on a cube plus a quadratic norm. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

def face (t z u d : ℤ) (A : Eis) : Eis :=
  1-⟨t,-t⟩*(⟨z+u,d⟩*A)

theorem face_parts (t z u d : ℤ) (A : Eis) :
    (face t z u d A).norm=1-3*t*((z+u)*A.re-d*A.im)+
      3*t^2*q (z+u) d*A.norm := by
  have base (C : Eis) :
      (1-(⟨t,-t⟩:Eis)*C).norm=1-3*t*C.re+3*t^2*C.norm := by
    simp [norm_formula,re_mul,im_mul]
    ring
  rw [face,base,map_mul,re_mul]
  simp [q,norm_formula]
  ring

def mark (X : Eis) : ℤ := X.re+X.im

theorem mark_face (t z u d : ℤ) (A Y : Eis) :
    mark Y ≡ mark (Y*face t z u d A) [ZMOD t] := by
  let X := -Y*((⟨1,-1⟩:Eis)*(⟨z+u,d⟩*A))
  have e : Y*face t z u d A=Y+⟨t,0⟩*X := by
    have j : (⟨t,-t⟩:Eis)=(⟨t,0⟩:Eis)*⟨1,-1⟩ := by ext <;> simp
    rw [face,j]
    unfold X
    ring
  rw [e]
  exact Int.modEq_iff_dvd.mpr ⟨mark X,by simp [mark,re_mul,im_mul];ring⟩

variable {n K t u v w z h : ℤ} {A Y : Eis}

theorem face_identity (e : u*v=K*t*A.re) (f : w=K*t*A.im)
    (g : z=u+v-3*K*t^2*A.norm)
    (s : n=K+u^3+v^3-3*u^2*v+3*(u-v)*w) :
    z^3+K*(face t z u (u-v) A).norm=n := by
  rw [face_parts,s]
  unfold q
  linear_combination (3*(z+u))*e -3*(u-v)*f+((z+u)^2-(z+u)*(u-v)+(u-v)^2)*g

theorem row (k : K=h*Y.norm) (e : u*v=K*t*A.re) (f : w=K*t*A.im)
    (s : n=K+u^3+v^3-3*u^2*v+3*(u-v)*w) :
    let z := u+v-3*K*t^2*A.norm
    ∃ X : Eis, mark Y ≡ mark X [ZMOD t] ∧ z^3+h*X.norm=n := by
  dsimp only
  refine ⟨_, mark_face t (u+v-3*K*t^2*A.norm) u (u-v) A Y,?_⟩
  rw [map_mul,←mul_assoc,←k]
  exact face_identity e f rfl s

#print axioms row

end Solid

end ThreeCubesResearch.NX
