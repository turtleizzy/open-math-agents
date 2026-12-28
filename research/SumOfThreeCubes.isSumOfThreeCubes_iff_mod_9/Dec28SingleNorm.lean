import Dec28BalanceAll

/-! Multiplication by a linear cubic element clears a square denominator using only the first power. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

section Algebra

variable {R : Type*} [CommRing R]

def adv (c d r : R) (P : Vec R) : Vec R :=
  ⟨c^2+r*P.r,-c*d+r*P.s,d^2+r*P.t⟩

def unitAt (t : R) (P : Vec R) : Vec R := ⟨1+t*P.r,t*P.s,t*P.t⟩

theorem transmute (n c d t : R) (P : Vec R) :
    mul n ⟨c,d,0⟩ (adv c d ((c^3+n*d^3)*t) P) =
      sc (c^3+n*d^3) (unitAt t (mul n ⟨c,d,0⟩ P)) := by
  apply Vec.ext <;> simp only [mul,adv,sc,unitAt] <;> ring

theorem norm_adv [IsDomain R] {n c d : R} (e : c^3+n*d^3≠0) (t : R) (P : Vec R) :
    N n (adv c d ((c^3+n*d^3)*t) P) =
      (c^3+n*d^3)^2*N n (unitAt t (mul n ⟨c,d,0⟩ P)) := by
  have h := congrArg (N n) (transmute n c d t P)
  rw [NormGrid.norm_mul,norm_sc,show N n ⟨c,d,0⟩=c^3+n*d^3 by simp [N]] at h
  apply mul_left_cancel₀ e
  rw [h]
  ring

end Algebra

theorem unitAt_mark {t m : ℤ} (h : m∣t) (n : ℤ) (P : Vec Eis) :
    Rel m 1 (N (n:Eis) (unitAt (t:Eis) P)) := by
  have e : Rel m 0 (t:Eis) := by
    simpa using Rel.cast (Int.modEq_iff_dvd.mpr (by simpa using h : m∣t-0))
  have r (z : Eis) : Rel m 0 ((t:Eis)*z) := by simpa using e.mul (Rel.refl z)
  have k : Rel m 1 (1+(t:Eis)*P.r) := by simpa using add_rel (Rel.refl 1) (r P.r)
  have he := norm_rel (U:=⟨1,0,0⟩) (V:=unitAt (t:Eis) P) n k (r P.s) (r P.t)
  simpa [N] using he

#print axioms norm_adv
#print axioms unitAt_mark

end ThreeCubesResearch.CubicBalance
