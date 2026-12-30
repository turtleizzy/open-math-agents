import Dec30QCCoxGrid

/-! One cyclic rotation from the cubic order into its Eisenstein extension. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary

theorem W2 : W^2=star W := by
  linear_combination W*Wtrace-Wnorm-Wtrace

theorem Z2 : (star W)^2=W := by
  linear_combination star W*Wtrace-Wnorm-Wtrace

theorem W3 : W^3=1 := by rw [pow_succ,W2,_root_.mul_comm,Wnorm]
theorem Z3 : (star W)^3=1 := by rw [pow_succ,Z2,Wnorm]

theorem Wne : W ≠ 0 := fun e => one_ne_zero (Wnorm.symm.trans (by rw [e,zero_mul]))

theorem Zne : star W ≠ 0 := fun e => one_ne_zero (Wnorm.symm.trans (by rw [e,mul_zero]))

theorem beta_eq (x z : ℤ) : beta x z=(x:Eis)+W*z := by
  apply QuadraticAlgebra.ext <;> simp [beta,W,re_mul,im_mul]

theorem beta_scaled (x z : ℤ) : beta x z=W*(star W*x+z) := by
  rw [beta_eq,mul_add,←_root_.mul_assoc,Wnorm,one_mul]

def turn (P : Vec ℤ) : Vec Eis := ⟨P.r,W*P.s,star W*P.t⟩

theorem turn_mul (n : ℤ) (P Q : Vec ℤ) :
    turn (mul n P Q)=mul (n:Eis) (turn P) (turn Q) := by
  apply Vec.ext <;> simp only [turn,mul,Int.cast_mul,Int.cast_add]
  · linear_combination -(n:Eis)*(P.s*(Q.t:Eis)+P.t*(Q.s:Eis))*Wnorm
  · linear_combination -(n:Eis)*P.t*Q.t*Z2
  · linear_combination -(P.s:Eis)*Q.s*W2

theorem turn_sc (k : ℤ) (P : Vec ℤ) : turn (sc k P)=sc (k:Eis) (turn P) := by
  apply Vec.ext <;> simp only [turn,sc,Int.cast_mul] <;> ring

theorem turn_theta (x : ℤ) : turn (thetaSub x)=sc W (thetaSub (star W*x)) := by
  apply Vec.ext <;> simp [turn,thetaSub,sc,←_root_.mul_assoc,Wnorm]

theorem norm_turn (n : ℤ) (P : Vec ℤ) :
    N (n:Eis) (turn P)=((N n P:ℤ):Eis) := by
  simp only [N,turn,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,
    Int.cast_ofNat,mul_pow,W3,Z3]
  linear_combination -3*(n:Eis)*P.r*P.s*P.t*Wnorm

theorem ev_turn (x : ℤ) (P : Vec ℤ) :
    ev (star W*x) (turn P)=((ev x P:ℤ):Eis) := by
  simp only [ev,turn,Int.cast_add,Int.cast_mul,Int.cast_pow,mul_pow,Z2]
  linear_combination ((P.s:Eis)*x+P.t*(x:Eis)^2)*Wnorm

theorem lift_mul (n : ℤ) (P Q : Vec ℤ) :
    liftE (mul n P Q)=mul (n:Eis) (liftE P) (liftE Q) := by
  simp [mul,liftE]

theorem lift_sc (k : ℤ) (P : Vec ℤ) : liftE (sc k P)=sc (k:Eis) (liftE P) := by
  simp [sc,liftE]

#print axioms turn_mul
#print axioms norm_turn
#print axioms ev_turn

end Cox

end ThreeCubesResearch.QC
