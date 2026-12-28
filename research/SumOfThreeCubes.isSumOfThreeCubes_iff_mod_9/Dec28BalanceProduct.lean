import Dec28BalanceDef

/-! A degree-six moving factor and a norm of degree twelve on the same level. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra

variable {n C D r Y : ℤ} {U : Vec ℤ}

theorem multiply (s : mul n U U=⟨C,-D,0⟩) (r : ℤ) :
    mul n (G n C D r) (NormGrid.R n (block n C D r U)) =
      ⟨C*(A n C D)^2+3*r^2*(B n C D r)^2,-D*(A n C D)^2,0⟩ := by
  rw [block,product_J,square n C D r U s]
  apply Vec.ext <;> simp only [G,L,A,B,W,mul,sc,sum3] <;> ring

theorem factor (s : mul n U U=⟨C,-D,0⟩)
    (he : C*(A n C D)^2+3*r^2*(B n C D r)^2=D*(A n C D)^2*Y) :
    N n (G n C D r)*(psi n C D r U).norm =
      (D*(A n C D)^2)^3*(Y^3-n) := by
  rw [psi,←norm_R,←norm_mul,multiply s,he]
  rw [N]
  ring

#print axioms multiply
#print axioms factor

end ThreeCubesResearch.CubicBalance
