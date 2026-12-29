import Dec26GCMatrix

/-!
The full orthogonal lattice, without a tracelessness condition.
Three rank-one matrices give a rational basis of its quotient by the
three-cubes space, and diagonalize the trace pairing integrally on that quotient.
-/

namespace ThreeCubesResearch.FX.Frame

open Matrix ThreeCubesResearch.Dec26GCMatrix

def tests (X : Mat) : Prop :=
  (X*M 1 0 0).trace=0 ∧ (X*M 0 1 0).trace=0 ∧ (X*M 0 0 1).trace=0

def A (x y z u v w : ℤ) : Mat :=
  M x y z + !![u,0,w-v; w-v,w,0; 0,0,v]

def R₁ : Mat := !![3,0,0; 0,0,0; 0,0,0]
def R₂ : Mat := !![0,-2,-2; 0,2,2; 0,1,1]
def R₃ : Mat := !![0,0,0; 2,1,2; 2,1,2]

def B (x y z u v w : ℤ) : Mat :=
  M x y z + u • R₁ + v • R₂ + w • R₃

theorem ortho (x y z u v w : ℤ) : tests (A x y z u v w) := by
  simp [tests,A,M,trace_fin_three]
  all_goals repeat' first | constructor | ring

theorem coordinates {X : Mat} (hX : tests X) :
    X=A (-(X 2 1)) (X 0 1) (-(X 2 0)) (X 0 0)
      (X 2 2-X 0 1-X 2 0) (X 0 1+X 1 1+X 2 0) := by
  simp [tests,M,trace_fin_three,mul_apply,Fin.sum_univ_three] at hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A,M] <;> omega

theorem trace_square (x y z u v w : ℤ) :
    trace (A x y z u v w * A x y z u v w)=u^2+v^2+w^2 := by
  simp [A,M,trace_fin_three]
  ring

theorem rank_frame (x y z u v w : ℤ) :
    (3:ℤ) • A x y z u v w=B (3*x+v+w) (3*y+2*v) (3*z+2*w) u v w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A,B,M,R₁,R₂,R₃] <;> ring

theorem determinant_split (x y z u v w : ℤ) :
    (B x y z u v w).det =
      x^3+y^3+z^3+
      3*(u*(4*y*z-(x+y+z)*(y+z))+v*(4*x*z-(x+y+z)*(x+z))+
        w*(4*x*y-(x+y+z)*(x+y)))+
      6*(u*v*(x+y)+u*w*(x+z)+v*w*(y+z))+3*u*v*w := by
  simp [B,M,R₁,R₂,R₃,det_fin_three]
  ring

theorem zero_iff {X : Mat} (hX : tests X) :
    (X*X).trace=0 ↔ ∃ x y z : ℤ, X=M x y z := by
  constructor
  · intro h
    obtain ⟨x,y,z,u,v,w,he⟩ : ∃ x y z u v w : ℤ, X=A x y z u v w :=
      ⟨_,_,_,_,_,_,coordinates hX⟩
    rw [he,trace_square] at h
    have hu : u=0 := by nlinarith [sq_nonneg v,sq_nonneg w]
    have hv : v=0 := by nlinarith [sq_nonneg u,sq_nonneg w]
    have hw : w=0 := by nlinarith [sq_nonneg u,sq_nonneg v]
    refine ⟨x,y,z,?_⟩
    rw [he,hu,hv,hw]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · rintro ⟨x,y,z,rfl⟩
    exact pair x y z x y z

theorem plane (t c u : ℤ) :
    (A t (-t) c u 0 0).det=c^3-u*c^2-3*u*c*t := by
  simp [A,M,det_fin_three]
  ring

theorem norm_one (n : ℤ) : ∃ X : Mat, tests X ∧ X.det=n ∧ (X*X).trace=1 := by
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h
  · refine ⟨A (-(n/3)) ( - (-(n/3))) 1 1 0 0,ortho _ _ _ _ _ _,?_,?_⟩
    · rw [plane]
      norm_num
      omega
    · rw [trace_square]
      decide
  · refine ⟨A (n/3+1) (-(n/3+1)) (-1) 1 0 0,ortho _ _ _ _ _ _,?_,?_⟩
    · rw [plane]
      norm_num
      omega
    · rw [trace_square]
      decide
  · refine ⟨A (n/3) (-(n/3)) 1 (-1) 0 0,ortho _ _ _ _ _ _,?_,?_⟩
    · rw [plane]
      norm_num
      omega
    · rw [trace_square]
      decide

#print axioms ortho
#print axioms coordinates
#print axioms trace_square
#print axioms rank_frame
#print axioms determinant_split
#print axioms zero_iff
#print axioms plane
#print axioms norm_one

end ThreeCubesResearch.FX.Frame
