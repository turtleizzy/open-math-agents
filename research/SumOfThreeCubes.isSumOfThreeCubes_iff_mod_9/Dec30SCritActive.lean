import Dec30SCritWindow
import Dec30LBActive

/-! An active prime for the window can be chosen above any bound,
including outside the prime divisors of 3n. -/
namespace ThreeCubesResearch.SCrit.Window
open Stride FX.Mesh DyadicCount RootBarrier SumOfThreeCubes Filter
open QC QC.Return QC.Band QC.Rim QC.Leap QC.Surge
variable {n K : ℤ} {T : ℕ → Vec} {S : Finset ℕ} {U V W X : Vec}
  {m p q a b c d h i j r s : ℕ}


attribute [local instance] Rotor.threeSize

theorem active_above (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (M : ℕ) : ∃ p : ℕ, M < p ∧ p.Prime ∧ Active T {p} := by
  obtain ⟨B,t⟩ := LB.three_above M
  obtain ⟨j,_,f⟩ := QC.Local.exceptional row s no B
  refine ⟨B.p j,t j,B.prime j,?_⟩
  intro p hp
  rw [Finset.mem_singleton.mp hp]
  exact ⟨B.prime j,fun y => QC.Local.rational_relation row (B.prime j) y f⟩

theorem active_outside (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (B : Finset ℕ) :
    ∃ p : ℕ, p ∉ B ∧ p.Prime ∧ p.Coprime (3*n.natAbs) ∧ Active T {p} := by
  obtain ⟨p,h,u,f⟩ := active_above row s no (max (B.sup id) (3*n.natAbs))
  have l : B.sup id < p := lt_of_le_of_lt (le_max_left _ _) h
  have g : 3*n.natAbs < p := lt_of_le_of_lt (le_max_right _ _) h
  have k : n ≠ 0 := fun y => no ⟨0,0,0,by simp [y]⟩
  exact ⟨p,fun hp => l.not_ge (Finset.le_sup (f:=id) hp),u,
    u.coprime_iff_not_dvd.mpr (fun d => g.not_ge
      (Nat.le_of_dvd (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr k)) d)),f⟩

#print axioms active_above
#print axioms active_outside

end ThreeCubesResearch.SCrit.Window
