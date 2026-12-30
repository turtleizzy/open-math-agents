import Dec30QCSplIntegral
import Dec30QCSplSharp
import Dec30QCSplRam
import Dec30QCSplResultant

/-! Full rank planes of shifted companions occur at exactly one integer shift. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

namespace Row

variable {P Q V W : Row}

theorem unique_shift (h : ℤ) :
    (∃ P Q : Row, nz P Q ∧ Full P Q (h-1)) ↔ h=3 := by
  constructor
  · rintro ⟨P,Q,n,f⟩
    have := ((full_iff n).mp f).1
    omega
  rintro rfl
  have p := sharp (i:=1) (j:=1) (h:=0) (by decide) isCoprime_one_left (one_dvd _)
  exact ⟨_,_,p.1,p.2.1⟩

#print axioms intercept
#print axioms unique_shift
#print axioms four_iff
#print axioms full_iff
#print axioms slopes_iff
#print axioms whole_iff
#print axioms Whole.substitute
#print axioms sharp
#print axioms contains
#print axioms primitive
#print axioms large
#print axioms need_six

end Row
end Spl

end ThreeCubesResearch.QC
