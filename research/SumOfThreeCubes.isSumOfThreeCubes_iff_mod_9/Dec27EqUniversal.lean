import Dec27EqSeed
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! All three linear tests can be one simultaneously at every signed level. Zero is the original predicate. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

def oddParameter (k : ℤ) :=
  19683*k^4+43740*k^3+36450*k^2+13499*k+1875

theorem odd_progression (k : ℤ) :
    Row (6*k+3) 1 (seed (9*k+5) (oddParameter k)) := by
  have e : base (9*k+5)^3+rad (9*k+5)*(3*oddParameter k-2)=6*k+3 := by
    unfold base rad oddParameter
    ring
  exact e ▸ progression (9*k+5) (oddParameter k)

theorem all_one (n : ℤ) : ∃ U : Mat, Row n 1 U := by
  by_cases h : n%3=1
  · have e : base 0^3+rad 0*(3*((n+2)/3)-2)=n := by
      norm_num [base,rad]
      omega
    exact ⟨_,e ▸ progression 0 ((n+2)/3)⟩
  by_cases h' : n%3=2
  · have e : base 1^3+rad 1*(3*((n+10)/3)-2)=n := by
      norm_num [base,rad]
      omega
    exact ⟨_,e ▸ progression 1 ((n+10)/3)⟩
  by_cases h6 : n%6=0
  · have e : -6*((-n/6-1)+1)=n := by omega
    exact ⟨_,e ▸ even_progression (-n/6-1)⟩
  have e : 6*(n/6)+3=n := by omega
  exact ⟨_,e ▸ odd_progression (n/6)⟩

theorem all_zero (n : ℤ) :
    (∃ U : Mat, Row n 0 U) ↔ SumOfThreeCubes.IsSumOfThreeCubes n := by
  constructor
  · rintro ⟨U,h⟩
    obtain ⟨x,y,z,e⟩ := (criterion n).mpr
      ⟨U,h.level,h.zero,h.sq,h.first,h.second,h.third⟩
    exact ⟨x,y,z,e.symm⟩
  rintro ⟨x,y,z,e⟩
  obtain ⟨U,l,o,s,a,b,c⟩ := (criterion n).mp ⟨x,y,z,e.symm⟩
  exact ⟨U,l,o,s,a,b,c⟩

#print axioms all_one
#print axioms all_zero

end ThreeCubesResearch.EqualTests
