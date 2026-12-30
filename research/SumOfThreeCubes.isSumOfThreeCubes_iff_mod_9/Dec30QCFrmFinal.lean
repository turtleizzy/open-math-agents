import Dec30QCFrmIff
import Dec30QCFrmGap
import Dec30QCFrmInert

/-! A strict inequality in the imaginary component is equivalent to the target. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


open SumOfThreeCubes

def Close (n k : ℤ) : Prop :=
  ∃ c d r z A B E G, 1 ≤ c ∧ c ≤ 6*|n| ∧ Offer n c d ∧ N n A ≠ 0 ∧
    Frame n c d r z A B E G ∧ |c*(Int.gcd r z:ℤ)*aim n k d r G| < |r|

theorem close_iff (hn : ¬∃ i : ℤ, i^3=n) : Close n k ↔ Find n k := by
  constructor
  · rintro ⟨c,d,r,z,A,B,E,G,t,u,v,a,f,g⟩
    have hr : r ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt g)
    obtain ⟨y,m,p⟩ := f.gap a g
    have eq := f.scalar k
    rw [m,error_eq,p,sub_self,mul_zero,mul_zero] at eq
    refine ⟨c,d,r,z,A,B,E,G,t,u,v,hr,f,?_⟩
    rw [← m] at eq
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ f.hc)) a)
      (EisensteinResidual.norm_pos (beta_ne hr z)).ne')
  rintro ⟨c,d,r,z,A,B,E,G,t,u,v,hr,f,g⟩
  obtain ⟨y,m,p⟩ := f.decode hr g
  have hs : y+z ≠ 0 := by
    intro l
    rw [show y= -z by omega] at p
    exact hn ⟨r,by unfold form at p; linear_combination p⟩
  refine ⟨c,d,r,z,A,B,E,G,t,u,v,m.symm ▸ mul_ne_zero f.hc hs,f,?_⟩
  rw [g,mul_zero,abs_zero]
  exact abs_pos.mpr hr

theorem close_target (hn : ¬∃ i : ℤ, i^3=n) : IsSumOfThreeCubes n ↔ Close n 0 :=
  (target hn).trans (close_iff hn).symm

#print axioms close_iff
#print axioms close_target
#print axioms nodal_supply
#print axioms same_factors
#print axioms incompatible

end Frm

end ThreeCubesResearch.QC
