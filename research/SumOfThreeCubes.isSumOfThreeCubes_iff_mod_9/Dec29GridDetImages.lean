import Dec29GridDetCriterion
import Dec27CREstimateEmbed

/-! Embedding the two cyclic sets of norm factors and computing their weighted sums. -/
namespace ThreeCubesResearch.GridDet

open NormGrid EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n a : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}
open CubicBalance.CREstimate
noncomputable section
variable {z X Y : ℂ}

def I₀ (z : ℂ) (A : Vec ℤ) := ev z (lifted (liftE A))
def I₁ (z : ℂ) (B : Vec Eis) := ev z (lifted B)
def I₂ (z : ℂ) (B : Vec Eis) := ev z (lifted (NormGrid.conj B))

theorem images (hz : z^3=n) (A : Vec ℤ) (B : Vec Eis) :
    I₀ z A*I₁ z B*I₂ z B=I₀ z (mul n A (R n B)) := by
  have emul (B C : Vec Eis) :
      I₁ z (mul (n:Eis) B C)=I₁ z B*I₁ z C := by
    simp only [I₁,lifted,ev,mul,map_add,map_mul,map_intCast]
    rw [← hz]
    ring
  have h : liftE (mul n A (R n B)) =
      mul (n:Eis) (liftE A) (liftE (R n B)) := by
    simp [liftE,mul]
  change I₁ z (liftE A)*I₁ z B*I₁ z (NormGrid.conj B)=I₁ z _
  rw [h,R_cast,emul,emul,mul_assoc]

theorem splitA (hz : z^3=n) (A : Vec ℤ) :
    I₀ z A * I₀ (z*w) A * I₀ (z*w^2) A = ((N n A:ℤ):ℂ) :=
  ((lifted_Z n A).trans (cubic_prod hz _)).symm

theorem splitB (hz : z^3=n) (B : Vec Eis) :
    I₁ z B * I₁ (z*w) B * I₁ (z*w^2) B = emb (N (n:Eis) B) :=
  ((lifted_norm n B).trans (cubic_prod hz _)).symm

theorem splitC (hz : z^3=n) (B : Vec Eis) :
    I₂ z B * I₂ (z*w) B * I₂ (z*w^2) B = emb (star (N (n:Eis) B)) := by
  rw [← norm_conj]
  exact splitB hz _

theorem fourth : (w^2)^2=w := by linear_combination w*w_cube

theorem weighted (X Y z : ℂ) (P : Vec ℤ) :
    (X+Y)*I₀ z P+(X*w^2+Y*w)*I₀ (z*w) P+(X*w+Y*w^2)*I₀ (z*w^2) P =
      3*(X*P.s*z+Y*P.t*z^2) := by
  simp only [I₀,ev,lifted,liftE,map_intCast,mul_pow,fourth]
  rw [show w^2= -w-1 by linear_combination w_sq]
  linear_combination -((P.s:ℂ)*z-(P.t:ℂ)*z^2)*(X-Y)*2*w_sq

theorem phase (q : Eis) :
    w*emb q+w^2*emb (star q) = -(q.re:ℂ)-q.im := by
  obtain ⟨a,b⟩ := q
  simp only [emb,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,star_mk]
  push_cast
  linear_combination ((a:ℂ)+b-b*w)*w_sq

#print axioms images
#print axioms splitA
#print axioms splitB
#print axioms splitC
#print axioms weighted
#print axioms phase
end

end ThreeCubesResearch.GridDet
