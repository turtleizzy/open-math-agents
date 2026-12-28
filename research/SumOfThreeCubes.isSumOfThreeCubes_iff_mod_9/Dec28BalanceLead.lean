import Dec28BalanceProgress
import Dec27DicksonLead

/-! The moving cofactor and the base have degree six. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra
open Dickson (Lead)

variable {n C D a b : ℤ} {r : ℕ → ℤ}

theorem lead_G (n C D : ℤ) (h : Lead 1 r a) :
    Lead 6 (fun i => N n (G n C D (r i))) (27*a^6*C^6) := by
  have l := (Lead.small (W n C D) (by decide : 2≠0)).add ((h.pow 2).scale (3*C^2))
  have s := Lead.small (D*C^2) (by decide : 2≠0)
  have t := Lead.small (-D^2*C) (by decide : 2≠0)
  have k := (((l.pow 3).add ((s.pow 3).scale n)).add ((t.pow 3).scale (n^2))).sub
    (((l.mul s).mul t).scale (3*n))
  rw [show 27*a^6*C^6=(3*C^2*a^2)^3 by ring]
  simpa [G,N,mul_assoc] using k

theorem lead_Y (n C D : ℤ) (h : Lead 1 r a) :
    Lead 6 (fun i => C*(A n C D)^2+3*r i^2*(B n C D (r i))^2) (27*a^6*C^4) := by
  have l := (Lead.small (2*C^3-n*D^3) (by decide : 2≠0)).add ((h.pow 2).scale (3*C^2))
  have k := (Lead.small (C*(A n C D)^2) (by decide : 6≠0)).add
    (((h.pow 2).scale 3).mul (l.pow 2))
  rw [show 27*a^6*C^4=3*a^2*(3*C^2*a^2)^2 by ring]
  simpa [B] using k

#print axioms lead_G
#print axioms lead_Y

end ThreeCubesResearch.CubicBalance
