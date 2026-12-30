import Dec30QCPivClear
import Dec30QCPivLift

/-! Exact deformation in both directions and the pointwise three-cube predicate. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


open SumOfThreeCubes

theorem Packet.full (hn : ¬∃ i : ℤ, i^3=n) (h : Packet n k c q r z A B E H) :
    N (n:Eis) H=gain c q*offset k c r z (N n A) := by
  obtain ⟨y,u,v⟩ := h.decode
  have hs : y+z ≠ 0 := by
    intro p
    rw [show y= -z by omega] at v
    exact hn ⟨r,by unfold form at v; linear_combination v⟩
  have hc : c ≠ 0 := by have := h.first.1; omega
  have sn : N n A ≠ 0 := by rw [u]; exact mul_ne_zero hc hs
  have p := h.toFactors.residual k h.second.1
  have e : error n k c r z (N n A)=0 := by rw [u,error_eq,v,sub_self,mul_zero]
  rw [e,Int.cast_zero,mul_zero] at p
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left
    (mul_ne_zero (Int.cast_ne_zero.mpr sn) (beta_ne h.ne z)))

def Ready (n k : ℤ) : Prop := ∃ c q r z A B E H, Packet n k c q r z A B E H

theorem ready_iff (hn : ¬∃ i : ℤ, i^3=n) :
    Ready n k ↔ ∃ r y z, r ≠ 0 ∧ form k r y z=n := by
  constructor
  · rintro ⟨c,q,r,z,A,B,E,H,h⟩
    obtain ⟨y,_,hy⟩ := h.decode
    exact ⟨r,y,z,h.ne,hy⟩
  · rintro ⟨r,y,z,hr,h⟩
    obtain ⟨c,q,A,B,E,H,j,_⟩ := encode hn hr h
    exact ⟨c,q,r,z,A,B,E,H,j⟩

theorem pointwise (hn : ¬∃ i : ℤ, i^3=n) :
    IsSumOfThreeCubes n ↔ Ready n 0 := by
  rw [ready_iff hn]
  simp only [form,mul_zero,zero_mul,sub_zero]
  constructor
  · rintro ⟨x,y,z,h⟩
    by_cases hx : x=0
    · have hy : y ≠ 0 := by intro v; exact hn ⟨z,by simpa [hx,v] using h.symm⟩
      exact ⟨y,x,z,hy,by linear_combination -h⟩
    · exact ⟨x,y,z,hx,h.symm⟩
  · rintro ⟨x,y,z,_,h⟩
    exact ⟨x,y,z,h.symm⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
      ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ i : ℤ, i^3=n) → Ready n 0 := by
  refine ⟨fun h n ha hn => (pointwise hn).mp ((h n).mpr ha),?_⟩
  intro h n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
  by_cases hn : ∃ i : ℤ, i^3=n
  · obtain ⟨i,rfl⟩ := hn
    exact ⟨i,0,0,by simp⟩
  · exact (pointwise hn).mpr (h n ha hn)

#print axioms Packet.full
#print axioms ready_iff
#print axioms pointwise
#print axioms criterion

end Piv

end ThreeCubesResearch.QC
