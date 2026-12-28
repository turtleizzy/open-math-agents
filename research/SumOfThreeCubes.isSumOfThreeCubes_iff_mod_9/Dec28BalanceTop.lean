import Dec28BalanceComplex

/-! Both coordinates of the normalized final factor have explicit leading terms. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra
open Dickson (Lead)

variable {a : ℤ} {r : ℕ → ℤ}

theorem top_J {f g : ℕ → ℤ} (l : Lead 2 f a) (h : Lead 2 g 0) :
    Top 2 (fun i => J (f i) (g i)) (a:Eis) := by
  constructor
  · simpa [J] using l.add h
  simpa [J] using h.scale 2

theorem top_N {P : ℕ → Vec Eis} {b : Eis} (n : ℤ)
    (x : Top 2 (fun i => (P i).r) b) (y : Top 2 (fun i => (P i).s) 0)
    (z : Top 2 (fun i => (P i).t) 0) :
    Top 6 (fun i => N (n:Eis) (P i)) (b^3) := by
  have v := ((x.cube.add (y.cube.scale n)).add (z.cube.scale ((n:Eis)^2))).sub
    (((x.mul y).mul z).scale (3*(n:Eis)))
  simpa [N,mul_assoc] using v

theorem linear_small (h : Lead 1 r a) (d : ℤ) :
    Lead 2 (fun i => r i*d) 0 := by
  simpa using h.mul (Lead.small d one_ne_zero)

theorem lead_psi (n C D : ℤ) (U : Vec ℤ) (h : Lead 1 r a) :
    Top 6 (fun i => psi n C D (r i) U) (↑(27*a^6*C^3:ℤ)) := by
  rw [show (27*a^6*C^3:ℤ)=(3*C*a^2)^3 by ring,Int.cast_pow]
  apply top_N (P:=fun i => block n C D (r i) U) n
  · apply top_J _ (linear_small h _)
    simpa [L] using (Lead.small (C^2) (by decide : 2≠0)).add ((h.pow 2).scale (3*C))
  · simpa [block,L,sc,join] using (top_J (Lead.small (-C*D) (by decide : 2≠0))
      (linear_small h (mul n U ⟨C,D,0⟩).s))
  simpa [block,L,sc,join] using (top_J (Lead.small (D^2) (by decide : 2≠0))
    (linear_small h (mul n U ⟨C,D,0⟩).t))

#print axioms lead_psi

end ThreeCubesResearch.CubicBalance
