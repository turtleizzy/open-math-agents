import Dec28EBTanCriterion
import Dec28EBTanLaw

/-! The two square divisibilities for arbitrary integral projective tangent directions. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

variable {n k : ℤ} {P D : Point ℤ} {A : Vec ℤ} {B : Vec Eis}

theorem divideS (h : Project n A B P) (m : mix n P D=0)
    (r : Multiplier (P 0) (P 1) (P 2) k) :
    ∃ X, mul n (mul n A A) X=sc k (deltaS D P) := by
  have q : N n (factor n B)=(P 0)^2-P 0*P 1+(P 1)^2 := by
    change N n (NormGrid.R n B)=_
    rw [norm_R,h.col,norm_formula];rfl
  have u := quotient (x:=P 0) (y:=P 1) (z:=P 2) (u:=D 0) (v:=D 1)
    (d:=P 3) (t:=D 2) (h:=D 3) (fun x y : ℤ => x+y) h.row
    (by simpa only [Int.cast_id] using (show P 0^2*D 0+P 1^2*D 1+P 2^2*D 2-n*P 3^2*D 3=0 from m))
    (by
      intro a b
      simp only [Int.cast_id,h.balance,S,q]
      exact ⟨-((2*P 0-P 1)*a+(2*P 1-P 0)*b),by ring⟩)
    (by
      simp only [Int.cast_id,h.balance,S]
      exact ⟨0,P 0+P 1,by ring⟩) r
  simp only [Int.cast_id,h.balance] at u
  exact u

theorem cast_H (P : Point ℤ) : liftE (H P)=hh (P 2:Eis) (P 3:Eis) := by
  apply Vec.ext <;> simp [liftE,H,hh]

theorem C_omega (P : Point ℤ) : C P=(P 0:Eis)+omegaE*P 1 := (omega_linear ..).symm

theorem N_partner (h : Project n A B P) :
    N (n:Eis) (partner n A B) = ((P 0:Eis)+P 1)*((P 0:Eis)+star omegaE*P 1) := by
  have u : N (n:Eis) (liftE A) = ((N n A:ℤ):Eis) := by simp [liftE,N]
  rw [partner,NormGrid.norm_mul,u,norm_conj,h.balance,h.col,C_omega]
  simp only [S,Int.cast_add,star_add,star_intCast,star_mul]
  ring

theorem divideC (h : Project n A B P) (m : mix n P D=0)
    (r : Multiplier (P 0) (P 1) (P 2) k) :
    ∃ Y, mul (n:Eis) (mul (n:Eis) B B) Y=sc (k:Eis) (deltaC D P) := by
  have g := congrArg (Int.castRingHom Eis) m
  simp only [mix,map_add,map_mul,map_sub,map_pow,map_zero,Int.coe_castRingHom] at g
  have u := quotient (x:=P 0) (y:=P 1) (z:=P 2) (u:=(D 0:Eis)) (v:=(D 1:Eis))
    (d:=(P 3:Eis)) (t:=(D 2:Eis)) (h:=(D 3:Eis)) (fun x y : Eis => x+omegaE*y)
    (h.aux.trans (cast_H P)) g
    (by
      intro a b
      rw [h.col,C_omega,N_partner h]
      exact omega_diff _ _ _ _)
    (by
      rw [h.col,C_omega]
      refine ⟨(P 0:Eis)*P 1,(P 0:Eis)+star omegaE*P 1,?_⟩
      rw [omega_pair];ring) r
  rw [h.col,←C_omega] at u
  rw [deltaC,cast_H,cast_H]
  exact u

#print axioms divideS
#print axioms divideC

end ThreeCubesResearch.FixedGrid
