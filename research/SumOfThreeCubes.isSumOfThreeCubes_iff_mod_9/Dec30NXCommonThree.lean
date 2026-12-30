import Dec30NXCommonAway

/-! The repeated-root alternative at the ramified prime. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {n x z : ℤ} {k : ℕ}

theorem critical_mod9 (h : 3^4∣1-2*x) :
    (line x).norm%9 = 7 ∧ (line (x+3^3)).norm%9 = 7 := by
  obtain ⟨a,d⟩ : 3∣x-2 := by omega
  have f (b : ℤ) : (line (3*b+2)).norm=7+9*(3*b+3*b^2) := by
    rw [line_formula];ring
  rw [show x=3*a+2 by omega,show 3*a+2+3^3=3*(a+9)+2 by ring,f,f]
  omega

theorem ready_three (ad : Positive n) (h : 3^4∣1-2*x)
    (e : z^3+(line x).norm ≡ n [ZMOD 9]) (b : k≠0)
    (v : Image (3^k) n (line x)) : Ready n 3 k := by
  obtain ⟨g,j⟩ := critical_mod9 h
  have c := DyadicNorm.cubic z
  unfold Positive at ad
  unfold Int.ModEq at e
  exact move_critical Int.prime_three h b v (at_sign (by omega)) (by omega)

#print axioms ready_three

end Common

end ThreeCubesResearch.NX
