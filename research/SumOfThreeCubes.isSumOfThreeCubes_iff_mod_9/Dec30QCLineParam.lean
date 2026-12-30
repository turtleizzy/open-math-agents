import Dec30QCLineAxis

/-! The integral progression and all its reductions over quotient rings. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {A : Type*} [CommRing A]

theorem cramer {a b c d e u v x y z X Y Z : A}
    (hd : d=a^2+e*b) (hc : u*d+v*c=1)
    (h : a*y+b*z=1) (k : -e*y+a*z=c*x)
    (H : a*Y+b*Z=1) (K : -e*Y+a*Z=c*X) :
    ∃ j, X=x+j*d ∧ Y=y+j*(-c*b) ∧ Z=z+j*(c*a) := by
  let m := y*Z-z*Y
  have i : Y-y= -b*m := by unfold m; linear_combination y*H-Y*h
  have l : Z-z=a*m := by unfold m; linear_combination z*H-Z*h
  have r : c*(X-x)=d*m := by linear_combination k-K-e*i+a*l-m*hd
  let j := u*(X-x)+v*m
  have t : m=j*c := by unfold j; linear_combination -m*hc-u*r
  refine ⟨j,?_,?_,?_⟩
  · unfold j
    linear_combination -(X-x)*hc+v*r
  · linear_combination i-b*t
  · linear_combination l+a*t

variable {M N R S x y z : ℤ}

theorem progression (hf : Frame M N R S) (hr : Row M N R S x y z)
    {X Y Z : ℤ} (hr' : Row M N R S X Y Z) :
    ∃ j, X=x+j*dx M N R S ∧ Y=y+j*dy M N S ∧ Z=z+j*dz M N R S := by
  obtain ⟨_,_,e⟩ := cop_dx hf
  exact cramer (det hf) e (row_iff.mp hr).1 (row_iff.mp hr).2 (row_iff.mp hr').1 (row_iff.mp hr').2

theorem reduced (hf : Frame M N R S) (hr : Row M N R S x y z)
    {X Y Z : A}
    (h : ((R:A)-S-3*(M:A)^3)*Y+(S-3*(M:A)^3)*Z=1)
    (k : -(R+3*(M:A)^3)*Y+((R:A)-S-3*(M:A)^3)*Z=3*(M:A)*N*X) :
    ∃ j : A, X=x+j*(dx M N R S : ℤ) ∧ Y=y+j*(dy M N S : ℤ) ∧ Z=z+j*(dz M N R S : ℤ) := by
  obtain ⟨u,v,e⟩ := cop_dx hf
  obtain ⟨h₀,k₀⟩ := row_iff.mp hr
  have h₁ := congrArg (fun a : ℤ => (a:A)) h₀
  have k₁ := congrArg (fun a : ℤ => (a:A)) k₀
  have h₂ := congrArg (fun a : ℤ => (a:A)) (det hf)
  have k₂ := congrArg (fun a : ℤ => (a:A)) e
  unfold dy dz
  push_cast at h₁ k₁ h₂ k₂ ⊢
  exact cramer h₂ k₂ h₁ k₁ h k

#print axioms progression
#print axioms reduced

end Line

end ThreeCubesResearch.QC
