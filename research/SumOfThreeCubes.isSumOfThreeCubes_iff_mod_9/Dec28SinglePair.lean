import Dec28SingleNorm

/-! An explicit integral pair when the substitution parameter is a multiple of the first power of A. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D r t m : ℤ} {U : Vec ℤ}

def slopeBlock (n C D r : ℤ) (U : Vec ℤ) : Vec Eis :=
  join ⟨3*C*r,0,0⟩ (mul n U ⟨C,D,0⟩)

theorem block_expand (n C D r : ℤ) (U : Vec ℤ) :
    block n C D r U=adv (C:Eis) D r (slopeBlock n C D r U) := by
  unfold block slopeBlock
  generalize mul n U ⟨C,D,0⟩=P
  apply Vec.ext <;> apply QuadraticAlgebra.ext <;>
    simp [join,J,L,sc,adv,sq] <;> ring

def single (n C D t : ℤ) (U : Vec ℤ) : Eis :=
  N (n:Eis) (unitAt t (mul (n:Eis) ⟨C,D,0⟩ (slopeBlock n C D (A n C D*t) U)))

theorem psi_single (ne : A n C D≠0) (t : ℤ) (U : Vec ℤ) :
    psi n C D (A n C D*t) U=(A n C D:Eis)^2*single n C D t U := by
  have nA : (C:Eis)^3+n*(D:Eis)^3≠0 := by
    have ne' : (A n C D:Eis)≠0 := by exact_mod_cast ne
    simpa only [A,Int.cast_add,Int.cast_mul,Int.cast_pow] using ne'
  rw [psi,block_expand]
  simp only [single,A,Int.cast_mul,Int.cast_add,Int.cast_pow]
  exact norm_adv nA _ _

theorem single_mark (n C D : ℤ) (U : Vec ℤ) (h : m∣t) :
    Rel m 1 (single n C D t U) := unitAt_mark h n _

#print axioms psi_single
#print axioms single_mark

end ThreeCubesResearch.CubicBalance
