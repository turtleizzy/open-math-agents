import SquarefreeAlmostPrimeCubics
import SquarefreeCancellationWindow

/-! Arithmetic synthesis of the bounded squarefree census and the height-124 cancellation reduction. -/
namespace ThreeCubesResearch.SquarefreeCubicApplication
open SumOfThreeCubes PrimeDenominatorForms SquarefreeMertensBlocks

theorem bounded_census_from_mertens (mertens : MertensInput) : BoundedCensus 42 := by
  intro n adm L
  by_cases integral : IsSumOfThreeCubes n
  · refine ⟨1,by decide,squarefree_one,fun p hp dv => (hp.not_dvd_one dv).elim,by simp,?_⟩
    simpa using integral
  obtain ⟨a,b,c,d,ha,endpoint,irr,family⟩ := of_admissible adm integral
  obtain ⟨u,v,_,non,sq,sift,card⟩ := SquarefreeBonferroni.forty_two mertens a b c d ha endpoint irr L
  let F := form a b c d u v
  refine ⟨F.natAbs,Int.natAbs_pos.mpr non,sq,?_,card,?_⟩
  · intro p hp dv;by_contra low;exact sift p hp (by omega) (Int.natCast_dvd.mpr dv)
  obtain ⟨x,y,z,eq⟩ := family u v
  change F^3*n=x^3+y^3+z^3 at eq
  rw [Int.natCast_natAbs]
  rcases abs_choice F with pos|neg
  · rw [pos];exact ⟨x,y,z,eq⟩
  · rw [neg];exact ⟨-x,-y,-z,by linear_combination -eq⟩

theorem window_from_mertens (mertens : MertensInput) :
    (∀n:ℤ, IsSumOfThreeCubes n ↔ Admissible n) ↔ CancellationWindow 124 :=
  window_124 SquarefreeCubicSieve.exists_pair (bounded_census_from_mertens mertens)

#print axioms bounded_census_from_mertens
#print axioms window_from_mertens
end ThreeCubesResearch.SquarefreeCubicApplication
