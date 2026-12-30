import Dec30QCBandIntervals

/-! Simultaneous logarithmic lower bounds throughout arbitrarily long intervals over any fixed active support. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem high_pair (row : Row n T) (nn : n ≠ 0) (g : Cubic T S K) (h : 36 ≤ a)
    (t : ((K*|n|^3)^3).natAbs ≤ a) (w : Sparse T S a) : High T S a ∨ High T S (6*a^2) := by
  have l : a ≤ 6*a^2 := by nlinarith
  by_contra! bad
  obtain ⟨q,U,_,y,e⟩ := spot_of_low h le_rfl l bad.1
  obtain ⟨r,V,z,_,f⟩ := spot_of_low h l le_rfl bad.2
  exact (far h t y z).not_ge (distance row nn g e f (by omega) (w _ _ _ _ e f))

theorem simultaneous (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (g : Cubic T S K) (a : ℕ) : ∃ b, a ≤ b ∧ High T S b := by
  have nn : n ≠ 0 := fun e => no ⟨0,0,0,by simp [e]⟩
  obtain ⟨b,l,w⟩ := sparse row s no f (max (max a 36) ((K*|n|^3)^3).natAbs)
  rcases high_pair row nn g (by omega) (by omega) w with e|e
  · exact ⟨_,by omega,e⟩
  exact ⟨_,by have : a ≤ b := by omega
              have : b ≤ 6*b^2 := by nlinarith
              omega,e⟩

theorem recurrence (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (hp : p.Prime) (x : Rotor.RationalAt T p) (a : ℕ) :
    ∃ b, a ≤ b ∧ High T S b := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  obtain ⟨K,k⟩ := one row s nc f hp x
  exact simultaneous row s no f k a

#print axioms high_pair
#print axioms simultaneous
#print axioms recurrence
end
end Band

end ThreeCubesResearch.QC
