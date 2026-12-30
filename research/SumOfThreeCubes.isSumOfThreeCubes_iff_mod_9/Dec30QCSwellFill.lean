import Dec30QCSwellDown

/-! Multiplying a supported modulus by one more prime power puts it inside the common interval. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem grow (x : Supported S d) (f : Active T S) (p0 : p ∈ S) (m : mass S ≤ b)
    (u : d ≤ 2^(3*b^2+b)) :
    ∃ q, Supported S q ∧ 2^(3*b^2) ≤ q ∧ q ≤ 2^(3*b^2+b) ∧ d ∣ q := by
  by_cases t : 2^(3*b^2) ≤ d
  · exact ⟨d,x,t,u,dvd_refl _⟩
  have hp := (f p p0).1
  have w : ∃ j, 2^(3*b^2) ≤ d*p^j :=
    ⟨_,(Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_mul_of_pos_left _ x.pos)⟩
  let j := Nat.find w
  have a : 2^(3*b^2) ≤ d*p^j := Nat.find_spec w
  have r : 0 < j := by
    by_contra! z
    exact t (by simpa [show j=0 by omega] using a)
  have c : d*p^(j-1) < 2^(3*b^2) := lt_of_not_ge
    (Nat.find_min w (show j-1 < j by omega))
  have y := power_support hp p0 j
  refine ⟨d*p^j,⟨Nat.mul_pos x.pos y.pos,?_⟩,a,?_,dvd_mul_right _ _⟩
  · intro l h t0
    rcases (h.dvd_mul.mp t0) with e|e
    · exact x.cover _ h e
    exact y.cover _ h e
  rw [show p^j=p^(j-1)*p by rw [← pow_succ];congr 1;omega,← mul_assoc,pow_add]
  exact Nat.mul_le_mul c.le ((mass_bound f p0).trans (Nat.pow_le_pow_right (by decide) m))

theorem all_bounds (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (a : S.Nonempty) (j : ℕ) :
    ∃ b, j ≤ b ∧
      (∀ q, Supported S q → 2^(3*b^2) ≤ q → q ≤ 2^(3*b^2+b) → Balanced S b q (T q)) ∧
      ∀ d, Supported S d → d ≤ 2^(3*b^2+b) → Bounds S b d (T d) := by
  obtain ⟨p,y⟩ := a
  obtain ⟨b,l,k⟩ := simultaneous row s no f (max j (mass S))
  refine ⟨b,by omega,k,fun d x u => ?_⟩
  obtain ⟨q,m,t,w,e⟩ := grow x f y (by omega) u
  apply (k q m t w).reduce _ e m.pos w
  apply Near.symm
  apply Near.of_dvd
  intro i
  rw [pow_one]
  exact row.compatible d q x.pos m.pos e i

#print axioms grow
#print axioms all_bounds
end
end Swell

end ThreeCubesResearch.QC
