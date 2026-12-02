import GreedyCubeTwists
import ExactScaledRationalPoints

/-! A prime scaling of an unrepresented target gives a rational point
whose exact common denominator equals that prime. -/
namespace ThreeCubesResearch.PrimeTwistRational
open SumOfThreeCubes GreedyCubeTwists

def AtPrime (m : ℤ) (p : ℕ) : Prop :=
  ∃v : Fin 3 → ℚ,v 0^3+v 1^3+v 2^3=m ∧
    ∀h : ℤ,(∀i : Fin 3,∃z : ℤ,(h:ℚ)*v i=z) ↔ (p:ℤ)∣h

theorem of_scale {m : ℤ} {p : ℕ} (pr : p.Prime) (no : ¬IsSumOfThreeCubes m)
    (up : Rep m p) : AtPrime m p := by
  obtain ⟨x,y,z,e⟩ := up
  let X : Fin 3 → ℤ := ![x,y,z]
  have unit : ∀l : ℕ,l.Prime → l∣p → ∃i : Fin 3,¬(l:ℤ)∣X i := by
    intro l lp ld
    obtain one|eq := (Nat.dvd_prime pr).mp ld
    · exact (lp.ne_one one).elim
    subst l
    by_contra! bad
    obtain ⟨a,ea⟩ := bad 0
    obtain ⟨b,eb⟩ := bad 1
    obtain ⟨c,ec⟩ := bad 2
    change x=(p:ℤ)*a at ea
    change y=(p:ℤ)*b at eb
    change z=(p:ℤ)*c at ec
    refine no ⟨a,b,c,?_⟩
    apply mul_left_cancel₀ (show (p:ℤ)^3≠0 by exact_mod_cast pow_ne_zero 3 pr.ne_zero)
    rw [ea,eb,ec] at e
    linear_combination e
  let v (i : Fin 3) := (X i:ℚ)/(p:ℚ)
  refine ⟨v,?_,ExactScaledRationalPoints.clears pr.pos X unit⟩
  change ((x:ℚ)/p)^3+((y:ℚ)/p)^3+((z:ℚ)/p)^3=m
  have eq : (p:ℚ)^3*(m:ℚ)=(x:ℚ)^3+(y:ℚ)^3+(z:ℚ)^3 := by exact_mod_cast e
  field_simp [show (p:ℚ)≠0 by exact_mod_cast pr.ne_zero]
  linear_combination -eq

theorem simultaneous {n : ℤ} {p q : ℕ} (pr : p.Prime) (no : ¬Rep n q) (rep : Rep n (p*q)) :
    AtPrime ((q:ℤ)^3*n) p := by
  apply of_scale pr no
  simpa [GreedyCubeTwists.Rep,mul_pow,mul_assoc] using rep

#print axioms simultaneous
end ThreeCubesResearch.PrimeTwistRational
