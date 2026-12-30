import Dec30QCSolidStart

/-! The product of one evaluation-lattice vector with the adjugate of another is divisible by the modulus. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid

variable {R : Type*} [CommRing R] {n x β : R} {P B : Vec R}

theorem between (hz : β ∣ n-x^3) (hP : β ∣ ev x P) (hB : β ∣ ev x B) :
    ∃ V, mul n B (adj n P) = sc β V := by
  obtain ⟨A,hA⟩ := divides_adjoint hz hP
  obtain ⟨u,hu⟩ := hB
  let D := adj n P
  have hr : -x*D.r+n*D.t=β*A.r := by
    simpa [thetaSub,mul,sc,D] using congrArg Vec.r hA
  have hs : -x*D.s+D.r=β*A.s := by
    simpa [thetaSub,mul,sc,D] using congrArg Vec.s hA
  have ht : -x*D.t+D.s=β*A.t := by
    simpa [thetaSub,mul,sc,D] using congrArg Vec.t hA
  unfold ev at hu
  refine ⟨⟨u*D.r+(B.s+x*B.t)*A.r+n*B.t*A.t,u*D.s+(B.s+x*B.t)*A.s+B.t*A.r,
    u*D.t+(B.s+x*B.t)*A.t+B.t*A.s⟩,?_⟩
  change mul n B D=_
  apply Vec.ext <;> simp only [mul,sc]
  · linear_combination D.r*hu+(B.s+x*B.t)*hr+n*B.t*ht
  · linear_combination D.s*hu+(B.s+x*B.t)*hs+B.t*hr
  · linear_combination D.t*hu+(B.s+x*B.t)*ht+B.t*hs

theorem index {n x β q : Eis} {P B : Vec Eis} (hb : β ≠ 0)
    (hz : β ∣ n-x^3) (hP : β ∣ ev x P) (hB : β ∣ ev x B) (eq : N n P=q*β) :
    ∃ V, mul n V P=sc (q.norm:Eis) B := by
  obtain ⟨V,hV⟩ := between hz hP hB
  have e : sc β (mul n V P)=sc (q*β) B := by
    rw [←mul_sc,←hV,adj_cancel,eq]
  refine ⟨sc (star q) V,?_⟩
  rw [mul_sc,NormGrid.norm_eis]
  apply Vec.ext
  · have r := congrArg Vec.r e
    apply mul_left_cancel₀ hb
    simp only [sc] at r ⊢
    linear_combination star q*r
  · have r := congrArg Vec.s e
    apply mul_left_cancel₀ hb
    simp only [sc] at r ⊢
    linear_combination star q*r
  · have r := congrArg Vec.t e
    apply mul_left_cancel₀ hb
    simp only [sc] at r ⊢
    linear_combination star q*r

#print axioms between
#print axioms index

end Flag.Solid

end ThreeCubesResearch.QC
