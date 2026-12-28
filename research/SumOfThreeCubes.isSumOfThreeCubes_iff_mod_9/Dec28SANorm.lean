import Dec28SACoeffs
import Dec28BalanceDef

/-! Comparison of the normalized norm polynomials with the two actual cubic norms. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra

section
variable {K : Type*} [CommRing K]

def realBlock (n C D r U V W : K) :=
  realNorm n (C^2+3*C*r^2) (-C*D) (D^2)
    (r*(U*C+n*W*D)) (r*(U*D+V*C)) (r*(V*D+W*C))

def imagBlock (n C D r U V W : K) :=
  imagNorm n (C^2+3*C*r^2) (-C*D) (D^2)
    (r*(U*C+n*W*D)) (r*(U*D+V*C)) (r*(V*D+W*C))

def gBlock (n C D r : K) :=
  N n ⟨C^3-n*D^3+3*C^2*r^2,D*C^2,-D^2*C⟩

theorem realBlock_scale (n C D r U V W e : K) :
    realBlock n (e^2*C) (e^2*D) (e*r) (e*U) (e*V) (e*W) =
      e^12*realBlock n C D r U V W := by
  unfold realBlock realNorm
  ring

theorem imagBlock_scale (n C D r U V W e : K) :
    imagBlock n (e^2*C) (e^2*D) (e*r) (e*U) (e*V) (e*W) =
      e^12*imagBlock n C D r U V W := by
  unfold imagBlock imagNorm
  ring

theorem gBlock_scale (n C D r e : K) :
    gBlock n (e^2*C) (e^2*D) (e*r) = e^18*gBlock n C D r := by
  unfold gBlock N
  ring

theorem A_scale (n C D e : K) :
    (e^2*C)^3 + n*(e^2*D)^3 = e^6*(C^3 + n*D^3) := by
  ring

theorem realBlock_eq (k x y : K) :
    realBlock (k^3*x) (k^4*a x) (k^3*delta x) (k^2*y) (-k^2) (2*k) 2 =
      k^24*evalE x (y^2) := by
  rw [← real_eq]
  unfold realBlock realNorm
  ring

theorem imagBlock_eq (k x y : K) :
    imagBlock (k^3*x) (k^4*a x) (k^3*delta x) (k^2*y) (-k^2) (2*k) 2 =
      k^24*(y*evalI x (y^2)) := by
  rw [← imag_eq]
  unfold imagBlock imagNorm
  ring

theorem gBlock_eq (k x y : K) :
    gBlock (k^3*x) (k^4*a x) (k^3*delta x) (k^2*y) = k^36*evalG x (y^2) := by
  rw [← normG_eq]
  unfold gBlock N omega
  ring

theorem A_eq (k x : K) :
    (k^4*a x)^3 + k^3*x*(k^3*delta x)^3 = k^12*alpha x := by
  rw [alpha_eq]
  ring

end

set_option maxHeartbeats 750000 in
theorem join_norm (n r s t i j l : ℤ) :
    N (n:Eis) ⟨J r i,J s j,J t l⟩ =
      J (realNorm n r s t i j l) (imagNorm n r s t i j l) := by
  apply QuadraticAlgebra.ext <;>
    simp only [N,J,realNorm,imagNorm,pow_succ,pow_zero,one_mul,re_add,im_add,re_sub,im_sub,
      re_mul,im_mul,re_intCast,im_intCast,re_ofNat,im_ofNat,Int.cast_id] <;> ring

theorem psi_eq (n C D r : ℤ) (U : Vec ℤ) :
    psi n C D r U = J (realBlock n C D r U.r U.s U.t) (imagBlock n C D r U.r U.s U.t) := by
  simp only [psi,block,join,CubicBalance.L,mul,sc,mul_zero,zero_add,add_zero,
    join_norm,realBlock,imagBlock]
  ring_nf

#print axioms realBlock_scale
#print axioms imagBlock_scale
#print axioms gBlock_scale
#print axioms realBlock_eq
#print axioms imagBlock_eq
#print axioms gBlock_eq
#print axioms A_eq
#print axioms join_norm
#print axioms psi_eq

end ThreeCubesResearch.CubicBalance.SkewAlgebra
