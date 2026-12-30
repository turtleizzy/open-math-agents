import Dec30NXSyncLift

/-! Representing any finite residue by the Eisenstein norm at primes away from three. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

open Polynomial

theorem three_eq : (3:ZMod 2)=1 := by decide

variable {p : ℕ} [hp : Fact p.Prime]

set_option backward.isDefEq.respectTransparency false in
theorem finite (i : ¬(p:ℤ)∣3) (n : ℤ) :
    ∃ x y : ℤ, (⟨x,y⟩:Eis).norm ≡ n [ZMOD p] := by
  have h : (3:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp i
  let f : (ZMod p)[X] := X^2-C (n:ZMod p)
  let g : (ZMod p)[X] := C 3*X^2
  have e : ∃ a b : ZMod p, a^2+3*b^2=n := by
    rcases hp.out.eq_two_or_odd with rfl | j
    · obtain ⟨a,b,e⟩ := ZMod.sq_add_sq 2 n
      exact ⟨a,b,by rw [three_eq,one_mul,e]⟩
    have hf : degree f=2 := degree_X_pow_sub_C (by decide) _
    have hg : degree g=2 := by rw [show g=C 3*X^2 by rfl,degree_C_mul h,degree_X_pow];rfl
    obtain ⟨a,b,j⟩ := FiniteField.exists_root_sum_quadratic hf hg (by rw [ZMod.card,j])
    simp only [f,g,eval_C,eval_X,eval_pow,eval_sub,eval_mul] at j
    exact ⟨a,b,by linear_combination j⟩
  obtain ⟨a,b,r⟩ := e
  refine ⟨a.valMinAbs+b.valMinAbs,2*b.valMinAbs,?_⟩
  rw [norm_formula,←ZMod.intCast_eq_intCast_iff]
  dsimp
  push_cast
  linear_combination r

#print axioms finite

end Sync

end ThreeCubesResearch.NX
