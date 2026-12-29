import Dec29CubeNormCriterion

/-! A divisor involution and the swap of the original two summands. -/
namespace ThreeCubesResearch.CubeNorm

open EisensteinResidual QuadraticAlgebra

def arg (u v : ℤ) : Eis := ⟨v,u⟩
def carrier (n u v : ℤ) := (n:Eis)-(arg u v)^3

def change (u v w r : ℤ) := u*v-w-(u-v)*r
def other (u v w k r : ℤ) := k+(u-v)*(2*w-u*v)+(u-v)^2*r

theorem change_twice (u v w k r : ℤ) :
    change u v (change u v w r) r=w ∧
    other u v (change u v w r) (other u v w k r) r=k := by
  unfold change other
  constructor <;> ring

theorem same_base (u v w k r : ℤ) :
    base u v (change u v w r) (other u v w k r)=base u v w k := by
  unfold change other base
  ring

theorem same_norm (u v w k r : ℤ) :
    (face u v (change u v w r)).norm-other u v w k r*r=(face u v w).norm-k*r := by
  simp [change,face,other,norm_formula]
  ring

theorem fixed_pole (u v w k r : ℤ) (t : (face u v w).norm=k*r) :
    pole u v (change u v w r) (other u v w k r)=other u v w k r*(u+v-r) := by
  have h := same_norm u v w k r
  rw [t] at h
  unfold pole
  linear_combination -h

theorem carrier_eq (u v w k : ℤ) :
    carrier (base u v w k) u v=(⟨3*(k+(u-v)*w),3*(u-v)*u*v⟩:Eis) := by
  ext <;> simp [carrier,base,arg,pow_succ] <;> ring

theorem divisor (u v w k r : ℤ) (t : (face u v w).norm=k*r) :
    (carrier (base u v w k) u v).norm=9*k*other u v w k r := by
  rw [carrier_eq,norm_formula]
  dsimp only [other]
  simp [face,norm_formula] at t
  linear_combination 9*(u-v)^2*t

theorem canonical (x y z : ℤ) :
    change (x+y) z ((x+y)*(z-y)) (x+y)=(y+x)*(z-x) ∧
    other (x+y) z ((x+y)*(z-y)) (content x y z) (x+y)=content y x z := by
  unfold change other content
  constructor <;> ring

#print axioms change_twice
#print axioms same_base
#print axioms fixed_pole
#print axioms divisor
#print axioms canonical

end ThreeCubesResearch.CubeNorm
