import Dec30QCProjMap
import Dec27TriShort

/-! A short factor of the first real evaluation lattice suffices. -/
namespace ThreeCubesResearch.QC

namespace Proj

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n x y z c : ℤ} {A B : Vec ℤ}

structure Factor (n c x y z : ℤ) (A B : Vec ℤ) : Prop where
  hc : 1 ≤ c ∧ c ≤ 6*|n|
  norm : N n A=c*(y+z)
  eval : y+z ∣ ev x A
  eq : mul n A B=sc c (thetaSub x)

theorem factor (hn : ¬∃ i : ℤ, i^3=n) (he : x^3+y^3+z^3=n) :
    ∃ c A B, Factor n c x y z A B := by
  have h := (Cox.away hn he).1
  have d := pair_divisor he
  obtain ⟨c,A,hc,_,a,b⟩ := ThreeFactors.short (fun i e => hn ⟨i,e.symm⟩) h d
  obtain ⟨B,e⟩ := divides_adjoint d a
  refine ⟨c,A,B,hc,b,a,sc_inj h ?_⟩
  rw [NormGrid.mul_comm,←mul_sc,←e,adj_cancel,b,sc_sc,_root_.mul_comm c]

def left (n : ℤ) (A B : Vec ℤ) := delta (adj n A) B
def rotated (n : ℤ) (A B : Vec ℤ) :=
  delta (adj (n:Eis) (turn A)) (sc (star W) (turn B))

theorem Factor.left_eq (f : Factor n c x y z A B) :
    mul n A (left n A B)=sc c (plane (x+y+z)) := by
  rw [left,mul_delta,mul_adj',f.eq,f.norm]
  apply Vec.ext <;> simp only [sc,scalar,delta,plane,thetaSub] <;> ring

theorem Factor.rotated_eq (f : Factor n c x y z A B) :
    mul (n:Eis) (turn A) (rotated n A B)=sc (c:Eis) (plane (star W*x+y+z)) := by
  rw [rotated,mul_delta,mul_adj',sc_mul,←turn_mul,f.eq,turn_sc,norm_turn,f.norm]
  apply Vec.ext <;> simp only [sc,scalar,delta,plane,thetaSub,turn,
    Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_zero]
  · ring
  · linear_combination -(c:Eis)*Wnorm
  · ring

#print axioms factor
#print axioms Factor.rotated_eq

end Proj

end ThreeCubesResearch.QC
