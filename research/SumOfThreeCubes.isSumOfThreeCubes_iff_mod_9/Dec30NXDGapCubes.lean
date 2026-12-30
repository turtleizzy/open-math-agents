import Dec30NXSolidIff
import Dec29FXFixedGap
import Dec26Image63Mark

/-! The missing rational input for the prescribed sum of one. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

open PrimeImage DyadicNorm InertResidualFactors

theorem no_sum {p : ℕ} (hp : p.Prime) (b : 2<p) (r : p%9=2)
    (a c : ℚ) : a^3+c^3≠(p:ℚ) := by
  intro e
  obtain ⟨x,y,h⟩ := minimal ⟨a,c,e⟩
  obtain ⟨_,t,j⟩ := clear h
  have g := Nat.prime_iff_prime_int.mp hp
  obtain ⟨C,_,cop,_,_,u,w,f,_⟩ := mark_exists g (by omega) (.inl (by omega)) t j
  have k : ¬(p:ℤ)∣C.norm := by
    rw [norm_formula]
    exact g.coprime_iff_not_dvd.mp (inert_coprime hp (by omega) cop)
  exact k ⟨_,f⟩

theorem no_pair {p : ℕ} {n : ℤ} (hp : p.Prime) (b : 2<p) (r : p%9=2)
    (h : 4*n=1-(p:ℤ)^2) :
    ¬∃ x y z : ℚ, (n:ℚ)=z^3+x^3+y^3 ∧ x+y=1 :=
  gap_no_pair (P:=(p:ℚ)) (by exact_mod_cast h) (by exact_mod_cast hp.pos)
    (no_sum hp b r)

#print axioms no_sum
#print axioms no_pair

end DGap

end ThreeCubesResearch.NX
