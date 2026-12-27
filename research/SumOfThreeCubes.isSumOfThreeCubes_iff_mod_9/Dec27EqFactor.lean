import Dec27EqSeed

/-! All integral equal-test rows and a cubic difference-of-squares identity. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

def coord (B A x r s e : ℤ) : Mat :=
  M x (B-x) (-A-B) + !![r,2*s-r-e,-2*e; 0,-s,r-2*s; 0,0,s-r]

def form (r s : ℤ) := r^2-r*s+s^2

theorem marks (B A x r s e : ℤ) :
    (coord B A x r s e).trace=0 ∧
    (coord B A x r s e*coord B A x r s e).trace=2*(form r s-A*e) ∧
    (coord B A x r s e*M 1 0 0).trace=e ∧
    (coord B A x r s e*M 0 1 0).trace=e ∧
    (coord B A x r s e*M 0 0 1).trace=e := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [coord,M,trace_fin_three,form] <;> ring

theorem row_iff {n e : ℤ} {U : Mat} : Row n e U ↔
    ∃ B A x r s : ℤ, U=coord B A x r s e ∧ U.det=n ∧ form r s=A*e := by
  constructor
  · intro u
    let x := -U 2 1
    let B := -U 1 0-U 2 0
    let A := U 2 0-B
    let r := U 0 0
    let s := x-B-U 2 0-U 1 1
    have hh : U=coord B A x r s e := by
      obtain ⟨_,z,_,j,k,l⟩ := u
      simp [M,trace_fin_three,mul_apply,Fin.sum_univ_three] at z j k l
      ext i w
      fin_cases i <;> fin_cases w <;> simp [coord,M,r,s,x,B,A] <;> omega
    refine ⟨B,A,x,r,s,hh,u.level,?_⟩
    have hq := u.sq
    rw [hh,(marks B A x r s e).2.1] at hq
    omega
  rintro ⟨B,A,x,r,s,rfl,h,hf⟩
  obtain ⟨z,sq,i,j,k⟩ := marks B A x r s e
  exact ⟨h,z,by rw [sq,hf];ring,i,j,k⟩

def mark (B A r s : ℤ) := B*(s-r)+6*B^2+8*B*A+3*A^2

def mid (B A r s e : ℤ) := B^2*e+3*((4*B+3*A)*mark B A r s -
  (7*B^3+16*B^2*A+12*B*A^2+3*A^3))

def proj (B A x r s e : ℤ) := B*(6*B*x-3*B^2+6*B*r-B*e+3*A*(r+s))

set_option maxHeartbeats 1100000 in
theorem factors (B A x r s e : ℤ) (h : form r s=A*e) :
    mid B A r s e ^ 2 - proj B A x r s e ^ 2 =
      12*(mark B A r s ^ 3 - B^3*(coord B A x r s e).det) := by
  simp [coord,M,det_fin_three,mid,proj]
  unfold form at h
  unfold mark
  linear_combination -12*B^2*(B*(s-r)+6*B^2+8*B*A+3*A^2)*h

#print axioms row_iff
#print axioms factors

end ThreeCubesResearch.EqualTests
