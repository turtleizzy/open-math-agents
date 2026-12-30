import Dec30QCFlagKey

/-! The second determinant divides a difference of two binary cubic values, up to T squared. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

namespace Key
variable (k : Key)

set_option maxHeartbeats 800000 in
theorem dual :
    (k.T^2-(k.R+k.S)*k.M)*(k.U+k.V)+3*k.R*k.S*k.H=k.T^2*k.W := by
  obtain ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,_⟩ := k
  simp only [W,T,M,R,S,U,V,H,Tr,F,norm_formula,star_mk,pow_succ,pow_zero,one_mul,
    re_mul,im_mul]
  ring

theorem second {L e : ℤ} (h : 3*k.B*L= -k.H)
    (hp : k.P*e=k.U+k.V-3*k.S*L) :
    k.P*(k.U+k.V+3*k.R*k.B*e)=k.T^2*k.W := by
  unfold P at hp ⊢
  linear_combination k.dual + 3*k.R*k.B*hp - 3*k.R*k.S*h

end Key

#print axioms Key.dual
#print axioms Key.second

end Flag

end ThreeCubesResearch.QC
