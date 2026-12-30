import Dec30QCLineParam

/-! The level changes by a linear term modulo the common leading root. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {A : Type*} [CommRing A]

def cub (x y z a b c j : A) := (x+j*a)^3+(y+j*b)^3+(z+j*c)^3
def axis (M N R S x y z : A) := cub x y z (dx M N R S) (dy M N S) (dz M N R S)

variable {M N R S x y z L e L' e' n n' : ℤ}

theorem leading (hf : Frame M N R S) :
    dx M N R S ^3+dy M N S ^3+dz M N R S ^3=P M N S ^3 := by
  unfold dx dy dz P
  rw [show -(3*M*N)=(-3)*M*N by ring]
  simp only [mul_pow,←hf.size]
  ring

theorem diff (h : Test M N R S n L e) (k : Test M N R S n' L' e')
    (hn : N ≠ 0) (j : ℤ) (hL : L'-L=j*N*P M N S) (he : e'-e=j*3*M*N*(R-2*S)) :
    N^2*(n'-n)=j*(-3*M*(R+S)+P M N S*(L'^2+L'*L+L^2+3*M*(e'+e))) := by
  apply mul_left_cancel₀ hn
  linear_combination k.level-h.level+(L'^2+L'*L+L^2+3*M*e')*hL+
    (1+3*M*L)*he-j*3*M*N*h.mark

theorem weighted (hf : Frame M N R S) (hr : Row M N R S x y z) (j k : ℤ) :
    ∃ c : ℤ, N^2*(axis M N R S x y z j-axis M N R S x y z k)=
      (j-k)*(-3*M*(R+S)+P M N S*c) := by
  refine ⟨_,diff (lift hf (along hf hr k)) (lift hf (along hf hr j)) hf.nz (j-k) ?_ ?_⟩
  · unfold dx dy dz P
    ring
  · unfold dy dz
    ring

#print axioms leading
#print axioms diff
#print axioms weighted

end Line

end ThreeCubesResearch.QC
