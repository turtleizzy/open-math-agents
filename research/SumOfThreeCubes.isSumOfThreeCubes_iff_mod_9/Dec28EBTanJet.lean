import Dec28EBTanFactor
import Dec28EBSecLaw

/-! Integral tangent directions and the polynomial lift of their third intersection. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

/-- An integral direction (U,V,D) in the tangent space to the
homogeneous lift at (A,B,P). None of the equations uses P explicitly. -/
structure Jet (n : ℤ) (A : Vec ℤ) (B : Vec Eis) (U : Vec ℤ) (V : Vec Eis) (D : Point ℤ) : Prop where
  row : dM n A U (factor n B) (dfactor n B V)=H D
  col : dN (n:Eis) B V = C D
  balance : dN n A U = S D

variable {n : ℤ} {P D : Point ℤ} {A U : Vec ℤ} {B V : Vec Eis}

theorem Jet.aux (j : Jet n A B U V D) :
    dM (n:Eis) B V (partner n A B) (dpartner n A U B V) = liftE (H D) := by
  rw [partner,partner_variation,j.row]

theorem Jet.polar (j : Jet n A B U V D) (h : Project n A B P) :
    mix n P D=0 := by
  have t : N n (factor n B)=(C P).norm := by
    change N n (NormGrid.R n B)=_
    rw [norm_R,h.col]
  have g := dN_mul n A U (factor n B) (dfactor n B V)
  rw [h.row,j.row,j.balance,t,h.balance,dN_factor,j.col,h.col] at g
  rw [norm_formula] at g
  simp only [H,dN,adj,mul,S,NormGrid.polar,C] at g
  unfold mix
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination -g

def tanA (n : ℤ) (A : Vec ℤ) (B : Vec Eis) (U : Vec ℤ) (V : Vec Eis) :=
  dcross n A U (factor n B) (dfactor n B V)

def tanB (n : ℤ) (A : Vec ℤ) (B : Vec Eis) (U : Vec ℤ) (V : Vec Eis) :=
  dcross (n:Eis) B V (partner n A B) (dpartner n A U B V)

theorem tanA_mul (h : Project n A B P) (j : Jet n A B U V D) :
    mul n (mul n A A) (tanA n A B U V)=deltaS D P := by
  rw [tanA,dcross_mul,j.row,h.row,j.balance,h.balance];rfl

theorem tanB_mul (h : Project n A B P) (j : Jet n A B U V D) :
    mul (n:Eis) (mul (n:Eis) B B) (tanB n A B U V)=deltaC D P := by
  rw [tanB,dcross_mul,j.aux,h.aux,j.col,h.col];rfl

#print axioms Jet.polar
#print axioms tanA_mul
#print axioms tanB_mul

end ThreeCubesResearch.FixedGrid
