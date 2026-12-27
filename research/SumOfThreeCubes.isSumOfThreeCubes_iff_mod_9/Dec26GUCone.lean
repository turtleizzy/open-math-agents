import Dec26GCMatrix

/-! Integral conic coordinates for two simultaneous matrix trace tests. -/
namespace ThreeCubesResearch.GUCone
open Dec26GCMatrix Matrix

def test (n t : ℤ) (U : Mat) : Prop :=
  U.det=n ∧ U.trace=0 ∧ (U*U).trace=0 ∧
    (U*M 1 0 0).trace=t ∧ (U*M 0 1 0).trace=t ∧ (U*M 0 0 1).trace=0

def mat (H G z a b t : ℤ) : Mat :=
  !![a,b,4*G-H+2*a-2*b-3*t+z;
     H+z,G-b-t+z,-b-t-z;
     -z,-2*G+H-a+b+t,-G-a+b+t-z]

def mark (H G z a b t : ℤ) :=
  H^2-2*G*H-H*(2*a+G)+2*H*b+2*H*t-(2*a+G)*z

def form (H g z : ℤ) :=
  3*(g-z)^2*H^2+2*H*(g+z)*(2*g-z)*(g-2*z)-9*g^2*z^2

def Point (n H g z D : ℤ) : Prop := 4*H*n+3*D^2=form H g z

variable {n H G z a b t g D : ℤ}

theorem traces (H G z a b t : ℤ) :
    let U := mat H G z a b t
    U.trace=0 ∧ (U*U).trace=2*(G^2+G*a-H*t+a^2) ∧
    (U*M 1 0 0).trace=t ∧ (U*M 0 1 0).trace=t ∧ (U*M 0 0 1).trace=0 := by
  simp [mat,M,trace_fin_three]
  ring_nf
  simp

set_option maxHeartbeats 700000 in
theorem det (H G z a b t : ℤ) :
    4*H*(mat H G z a b t).det+3*mark H G z a b t^2-form H (G-H) z=
    4*(G^2+G*a-H*t+a^2)*(-G*H+H^2+2*H*z+3*z^2) := by
  simp [mat,det_fin_three,mark,form]
  ring

theorem matrix_of_point (hH : H≠0) (h : Point n H (G-H) z (mark H G z a b t))
    (ht : H*t=a^2+a*G+G^2) : test n t (mat H G z a b t) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := traces H G z a b t
  refine ⟨?_,h₁,?_,h₃,h₄,h₅⟩
  · apply mul_left_cancel₀ (show 4*H≠0 from mul_ne_zero (by decide) hH)
    unfold Point at h
    linear_combination det H G z a b t - h - 4*(-G*H+H^2+2*H*z+3*z^2)*ht
  linear_combination h₂ - 2*ht

theorem point_of_matrix {U : Mat} (h : test n t U) :
    ∃ H G z a b : ℤ, U=mat H G z a b t ∧ H*t=a^2+a*G+G^2 ∧
      Point n H (G-H) z (mark H G z a b t) := by
  obtain ⟨hn,ht,hq,hx,hy,hz⟩ := h
  let H := U 1 0+U 2 0
  let G := U 1 1+U 0 1+t+U 2 0
  let z := -U 2 0
  let a := U 0 0
  let b := U 0 1
  have he : U=mat H G z a b t := by
    simp [M,trace_fin_three,mul_apply,Fin.sum_univ_three] at hx hy hz ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat,H,G,z,a,b] <;> omega
  rw [he] at hn hq
  have h₂ := (traces H G z a b t).2.1
  have hk : H*t=a^2+a*G+G^2 := by
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination h₂-hq
  refine ⟨H,G,z,a,b,he,hk,?_⟩
  unfold Point
  rw [←hn]
  linear_combination det H G z a b t - 4*(-G*H+H^2+2*H*z+3*z^2)*hk

theorem exact_iff (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔ ∃ U : Mat, test n 0 U := criterion n

theorem Point.norm (o : Point n H g z D) :
    (2*H^2+3*H*(g+z)+3*g*z)^2+3*D^2=4*H*((H+g+z)^3-n) := by
  unfold Point form at o
  linear_combination o

theorem Point.extract {w x : ℤ} (h : Point n H g z D) (hH : H≠0)
    (he : H+g+z=w) (hD : D=H*(2*x+H))
    (hm : (2*H^2+3*H*(g+z)+3*g*z)^2=H^4) :
    x^3+(-H-x)^3+w^3=n := by
  have e := h.norm
  rw [he,hD,hm] at e
  apply mul_left_cancel₀ (show 4*H≠0 from mul_ne_zero (by decide) hH)
  linear_combination -e

#print axioms matrix_of_point
#print axioms point_of_matrix
#print axioms Point.extract
end ThreeCubesResearch.GUCone
