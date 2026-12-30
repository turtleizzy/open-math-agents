import Dec30QCJetLift

/-! One step of descent at a full leading face. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

structure Row {R : Type*} [CommRing R] (A B G : R[X]) : Prop where
  left : IsUnit A.leadingCoeff
  right : IsUnit B.leadingCoeff
  ab : IsCoprime A B
  ag : IsCoprime A G
  bg : IsCoprime B G
  total : ∃ h : R, 3*(C h)^3=0 ∧ C h ∣ A+B+G
  cubic : ∃ n : R, (A+B+G)^3=C n+24*(A*B*G)

namespace Row

variable {R : Type*} [CommRing R] [CharP R 9] {A B G : R[X]}

theorem deriv (r : Row A B G) :
    3*derivative A=0 ∧ 3*derivative B=0 ∧ 3*derivative G=0 := by
  apply factors r.left r.right r.ab r.ag r.bg
  obtain ⟨h,hh,V,hV⟩ := r.total
  obtain ⟨n,hn⟩ := r.cubic
  rw [hV,mul_pow] at hn
  have he := congrArg derivative hn
  rw [derivative_mul,derivative_pow,derivative_C,derivative_pow,derivative_add,
    derivative_C,derivative_mul,derivative_ofNat] at he
  have hc : C (↑(3:ℕ):R)=(3:R[X]) := by
    rw [map_natCast]
    norm_num
  rw [hc] at he
  norm_num only [Nat.reduceSub,zero_mul,mul_zero,zero_add] at he
  linear_combination he-V^2*derivative V*hh+3*derivative (A*B*G)*nine (R:=R)

theorem contract_row (hf : CubeKernel R) (r : Row A B G) :
    Row (contract 3 A) (contract 3 B) (contract 3 G) := by
  obtain ⟨ha,hb,hg⟩ := r.deriv
  refine ⟨(leading r.left ha).1,(leading r.right hb).1,
    contract_coprime hf r.ab ha hb,contract_coprime hf r.ag ha hg,
    contract_coprime hf r.bg hb hg,?_,?_⟩
  · obtain ⟨h,hh,V,hV⟩ := r.total
    refine ⟨h,hh,contract 3 V,?_⟩
    have hq := congrArg (contract 3) hV
    rw [contract_add (by decide : 3 ≠ 0),contract_add (by decide : 3 ≠ 0),mul_comm (C h)] at hq
    rw [hq,← expand_C (R:=R) 3 h,contract_mul_expand (by decide : 3 ≠ 0),mul_comm,expand_C]
  obtain ⟨n,hn⟩ := r.cubic
  refine ⟨n,expand_injective (by decide : 0 < 3) ?_⟩
  rw [map_pow,map_add,map_add,map_add,expand_C,map_mul,map_ofNat,map_mul,map_mul]
  have hA := project ha
  have hB := project hb
  have hG := project hg
  rw [cube_transfer hf (A:=A+B+G) (by linear_combination hA+hB+hG),hn]
  linear_combination -8*expand R 3 (contract 3 B)*expand R 3 (contract 3 G)*hA-
    8*A*expand R 3 (contract 3 G)*hB-8*A*B*hG

#print axioms deriv
#print axioms contract_row

end Row

end Jet

end ThreeCubesResearch.QC
