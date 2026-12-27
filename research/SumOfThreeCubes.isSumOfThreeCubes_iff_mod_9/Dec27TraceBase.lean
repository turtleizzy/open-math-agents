import Dec26AnalyticCyclicAudit
import Dec26RemRamified
import AffineTargetSections

/-! The degree-one function field has no extra points on either of
the two cubic twists at a level of 3-adic valuation one. -/
namespace ThreeCubesResearch.CoordTrace
open Polynomial CyclicField

theorem eisenstein_cube {q : ℚ} (u : K) (he : u^3=base q) :
    ∃ t : ℚ, t^3=q := by
  obtain ⟨a,b⟩ := u
  have h : (⟨a,b⟩:K)^3=⟨q,0⟩ := he
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [pow_succ] at hr hi
  have zero : 3*a*b*(a-b)=0 := by linear_combination hi
  rcases mul_eq_zero.mp zero with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · have ha := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      subst a
      exact ⟨b,by linear_combination hr⟩
    · subst b
      exact ⟨a,by linear_combination hr⟩
  · have hab := sub_eq_zero.mp h1
    subst b
    exact ⟨-a,by linear_combination hr⟩

theorem linear_irred {n : ℤ} (hn : 3∣n) (h9 : ¬9∣n) :
    Irreducible (liftQ (C (n:ℚ)-X^3)) := by
  have hi : Irreducible (X^3-C (base (n:ℚ))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]
      decide
    intro u hu
    have h : u^3=base (n:ℚ) := by simpa [IsRoot,sub_eq_zero] using hu
    obtain ⟨t,ht⟩ := eisenstein_cube u h
    exact CuspRem.no_cuberoot hn h9 t ht
  change Irreducible ((C (n:ℚ)-X^3).map base)
  rw [Polynomial.map_sub,Polynomial.map_pow, map_X, map_C, ← neg_sub]
  exact hi.prime.neg.irreducible

noncomputable def baseD (n : ℤ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (C (n:ℚ)-X^3)

theorem no_linear_pair {n : ℤ} (hn : 3∣n) (h9 : ¬9∣n) :
    ¬∃ x y : RatFunc ℚ, baseD n=x^3+y^3 := by
  intro h
  have lf : (C (n:ℚ)-X^3).leadingCoeff=(-1:ℚ)^3 := by
    rw [leadingCoeff_sub_of_degree_lt' (by compute_degree!)]
    norm_num
  refine scaled_hard_obstruction (n:=n) (t:=0) (z:=0) (r:=1)
    lf ((Dec26AnalyticCyclicAudit.rational_pair _).mpr h) hn h9 (by decide) ?_
    (linear_irred hn h9)
  simp

theorem torsion_at_infinity {x y : ℚ} (h : y^2=x^3+16) : x=0 := by
  have hh : (y/4)^2=4*(x/4)^3+1 := by linear_combination h/16
  have := AffineTargetSections.plus_curve hh
  linarith

#print axioms linear_irred
#print axioms no_linear_pair
#print axioms torsion_at_infinity

end ThreeCubesResearch.CoordTrace
