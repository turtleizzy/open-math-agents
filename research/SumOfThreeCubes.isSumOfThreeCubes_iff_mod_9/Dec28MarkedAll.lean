import Dec28MarkedJoint
import Dec28MarkedZero
import Dec27Transfer

/-! A simultaneous real and congruence approximation, with an explicit nonzero defect. -/
namespace ThreeCubesResearch.CubicBalance

open ResidualTransfer

def MarkedApproximation (n : ℤ) :=
  ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ (M : ℕ) (L B : ℤ), 0<M → 0<L → Marked (s*n) L B M

theorem marked_suffices {n : ℤ} (ad : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    MarkedApproximation n := by
  obtain ⟨s,hs,h⟩ := orient ad
  refine ⟨s,hs,?_⟩
  intro M L B hm p
  by_cases e : s*n=0
  · rw [e]
    exact zero_marked p hm B
  obtain ⟨P,N,_,dv,r⟩ := enlarge e 7 M hm
  obtain ⟨Y,d,X,Z,he,hb,hy,ht,hne,hc⟩ := joint r h p B
  exact ⟨Y,d,X,Z,he,hb,hy,ht,hne,hc.of_dvd (by exact_mod_cast dv)⟩

private theorem impossible : ∀ x y z : ZMod 9, ¬(x^3+y^3+z^3=4 ∨ x^3+y^3+z^3=5) :=
  by decide +kernel

/-- The integer sum defect is simultaneously small relative to a growing divisor
and zero modulo a prescribed modulus. It is required to be nonzero in the integers. -/
theorem marked_iff_mod_9 : ∀ n : ℤ,
    (∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ (M : ℕ) (L B : ℤ), 0<M → 0<L →
      ∃ Y d X Z : ℤ, Y^3-s*n=d*(X^2-X*Z+Z^2) ∧ B<d ∧ L*d<Y ∧
        L*|X+Z-d| <d ∧ X+Z≠d ∧ X+Z ≡ d [ZMOD M]) ↔
    ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  intro n
  refine ⟨?_,marked_suffices⟩
  rintro ⟨s,hs,h⟩
  obtain ⟨Y,d,X,Z,e,_,_,_,_,m⟩ := h 9 1 0 (by decide) (by decide)
  have h9 := (product_congruence hs e m).of_mul_right (X^2-X*Z+Z^2)
  intro bad
  apply impossible (↑(s*Y)) (↑(-s*X)) (↑(-s*Z))
  rcases bad with ha|ha
  · left
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 9).mpr (h9.trans ha)
  right
  simpa using (ZMod.intCast_eq_intCast_iff _ _ 9).mpr (h9.trans ha)

#print axioms marked_iff_mod_9

end ThreeCubesResearch.CubicBalance
