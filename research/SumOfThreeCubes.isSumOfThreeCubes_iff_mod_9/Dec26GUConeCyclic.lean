import Dec26GUCone

/-! The remaining norm cofactor is a cyclic determinant. -/
namespace ThreeCubesResearch.GUCone
open Dec26GCMatrix Matrix

def Norm {K : Type*} [CommRing K] (g z v : K) := v^2-v*g*z+(g*z)^2

def frame (U : Mat) : Mat :=
  !![0,0,1; U 2 0,U 2 1,U 2 2; (U*U) 2 0,(U*U) 2 1,(U*U) 2 2]

def companion (n : ℤ) : Mat := !![0,1,0;0,0,1;n,0,0]

def data (H G z a b t : ℤ) := H*(-2*G+H-a+b+t)-a*z

theorem frame_neg (U : Mat) : (frame (-U)).det = -(frame U).det := by
  simp [frame,det_fin_three]
  ring

set_option maxHeartbeats 700000 in
theorem factors (H G z a b t : ℤ) :
    let U := mat H G z a b t
    let k := -(frame U).det
    let g := G-H
    let r := g-z
    let v := data H G z a b t
    let E := a^2+a*G+G^2-H*t
    Norm g z v-H*k=z^2*E ∧
    (r^2+3*r*z-3*v)*r-z^3-U.det-3*k=(g-2*z)*E := by
  simp only [Norm,data]
  simp [mat,frame,det_fin_three]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
private theorem action (H G z a b t : ℤ) :
    let U := mat H G z a b t
    let E := a^2+a*G+G^2-H*t
    frame U*U=companion U.det*frame U+
      !![0,0,0;0,0,0; -E*z,E*U 2 1,E*U 2 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,frame,companion,det_fin_three,mul_apply,Fin.sum_univ_three] <;> ring

variable {n H G z a b t v : ℤ}

theorem conjugate {U : Mat} (o : test n t U) :
    frame U*U=companion n*frame U := by
  have h := o.1
  obtain ⟨H,G,z,a,b,e,et,_⟩ := point_of_matrix o
  subst U
  have he := action H G z a b t
  dsimp only at he
  rw [←et,sub_self,h] at he
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem primitive (hn : H≠0) (ht : H*t=a^2+a*G+G^2)
    (hv : data H G z a b t=v) (hH : H=Norm (G-H) z v) :
    (frame (mat H G z a b t)).det = -1 := by
  have e := (factors H G z a b t).1
  rw [hv,←hH,←ht,sub_self] at e
  apply mul_left_cancel₀ hn
  linear_combination e

theorem at_triple (x y z : ℤ) :
    (frame (M x y z)).det=(x+y)*(x^2-x*z+z^2) := by
  simp [frame,M,det_fin_three]
  ring

#print axioms conjugate
#print axioms primitive
#print axioms at_triple
end ThreeCubesResearch.GUCone
