import Dec28EBRamPure

/-! Cubic norms divisible by 81 force coefficientwise divisibility by three. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

variable {n : ℤ}

def Ramified (n : ℤ) : Prop := 3∣n ∧ ¬9∣n

theorem cancel_eis (j : Ramified n) {B : Vec Eis}
    (h : (81:Eis)∣N (n:Eis) B) : ∃ V, B=sc 3 V := by
  obtain ⟨⟨k,rfl⟩,j⟩ := j
  have u : ¬3∣k := by omega
  have t : ¬rho∣(k:Eis) := by rwa [rho_int]
  obtain ⟨q,hq⟩ := h
  obtain ⟨a,b,c⟩ := B
  push_cast at hq
  exact pure_cancel rho_prime t rho_sq hq

theorem cancel_int (j : Ramified n) {A : Vec ℤ}
    (h : (81:ℤ)∣N n A) : ∃ U, A=sc 3 U := by
  have eq : N (n:Eis) (liftE A)=((N n A:ℤ):Eis) := by simp [N,liftE]
  have d : (81:Eis)∣N (n:Eis) (liftE A) := by
    rw [eq]
    simpa using map_dvd (Int.castRingHom Eis) h
  obtain ⟨U,t⟩ := cancel_eis j d
  have q (v : Eis) : (3*v).re=3*v.re := by
    rw [show (3:Eis)=((3:ℤ):Eis) by simp]
    simp [re_mul]
  exact ⟨⟨U.r.re,U.s.re,U.t.re⟩,Vec.ext
    (by simpa only [liftE,sc,re_intCast,Int.cast_id,q] using congrArg re (congrArg Vec.r t))
    (by simpa only [liftE,sc,re_intCast,Int.cast_id,q] using congrArg re (congrArg Vec.s t))
    (by simpa only [liftE,sc,re_intCast,Int.cast_id,q] using congrArg re (congrArg Vec.t t))⟩

#print axioms cancel_eis
#print axioms cancel_int

end ThreeCubesResearch.FixedGrid
