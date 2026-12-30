import Dec30NXDGapLevel

/-! Arbitrarily large gaps on the prescribed pair sum, with the qualitative approximation and rational obstruction. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

def Approx (n h : ℤ) : Prop :=
  ∀ m : ℤ, m≠0 → ∀ B : ℤ, ∃ x y z : ℤ,
    n=z^3+h*(x^2-x*y+y^2) ∧ m∣x+y-h ∧ B < |z|

theorem one {n : ℤ} (i : n%9=6) : Approx n 1 := by
  intro m j B
  obtain ⟨X,z,g,e,v⟩ := Solid.positive_reach (n:=n) (by unfold Solid.Positive;omega) j B
  exact ⟨X.re,X.im,z,by rw [←norm_formula,e],g.dvd,v⟩

theorem Approx.local_test {n h : ℤ} (s : Approx n h) : Local n h := by
  apply of_norm
  intro m i
  obtain ⟨x,y,z,e,j,_⟩ := s m i 0
  exact ⟨x,y,z,e,j⟩

def Large (H : ℕ) (h : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ H<p ∧ (p:ℤ)∣h

theorem gap (H B : ℕ) :
    ∃ n : ℤ, n < -(B:ℤ) ∧ n%9=6 ∧ Approx n 1 ∧
      (¬∃ x y z : ℚ, (n:ℚ)=z^3+x^3+y^3 ∧ x+y=1) ∧
      (∀ h : ℤ, ¬ Large H h → (Local n h ↔ h=1)) ∧
      (∀ x y z : ℤ, x^3+y^3+z^3=n → Large H (x+y) ∧ Large H (y+z) ∧ Large H (z+x)) := by
  obtain ⟨n,i,k⟩ := levels H B
  refine ⟨n,i,k.1,one k.1,k.2.2.1,?_,?_⟩
  · intro h g
    constructor
    · intro s
      exact k.unique s (fun q hp d => le_of_not_gt fun v => g ⟨q,hp,v,d⟩)
    rintro rfl
    exact (one k.1).local_test
  intro x y z e
  exact ⟨k.large (z:=z) (by linear_combination e),k.large e,
    k.large (z:=y) (by linear_combination e)⟩

#check gap
#print axioms gap
#print axioms Approx.local_test

end DGap

end ThreeCubesResearch.NX
