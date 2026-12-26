import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The unrestricted integer square discriminant list for the unweighted
prime-mean criterion. No squarefreeness of the pair sum is assumed. -/
namespace ThreeCubesResearch.Dec26AnalyticFullList

theorem integer_pair_of_square (x d u n : ℤ)
    (hp : u^2 ≡ d^2 [ZMOD 4]) (he : 3*d*u^2=4*(n-x^3)-d^3) :
    ∃ y z : ℤ, y+z=d ∧ y-z=u ∧ x^3+y^3+z^3=n := by
  obtain ⟨j, hj⟩ := hp.dvd
  have hpar : 2 ∣ d-u := by
    obtain ⟨a, ha | ha⟩ := Int.even_or_odd' d <;>
      obtain ⟨b, hb | hb⟩ := Int.even_or_odd' u <;>
      subst d <;> subst u <;> ring_nf at hj ⊢ <;> omega
  obtain ⟨k,hk⟩ := hpar
  refine ⟨u+k,k, by omega, by omega, ?_⟩
  rw [show d=u+2*k by omega] at he
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  linear_combination he

theorem integer_pair_iff_square (x d n : ℤ) :
    (∃ y z : ℤ, y+z=d ∧ x^3+y^3+z^3=n) ↔
    ∃ v u : ℤ, v=u^2 ∧ v ≡ d^2 [ZMOD 4] ∧ 3*d*v=4*(n-x^3)-d^3 := by
  constructor
  · rintro ⟨y,z,rfl,hn⟩
    refine ⟨(y-z)^2,y-z,rfl, Int.modEq_iff_dvd.mpr ⟨y*z, by ring⟩, ?_⟩
    rw [← hn]
    ring
  · rintro ⟨v,u,rfl,hp,he⟩
    obtain ⟨y,z,h1,_,h2⟩ := integer_pair_of_square x d u n hp he
    exact ⟨y,z,h1,h2⟩

end ThreeCubesResearch.Dec26AnalyticFullList
#print axioms ThreeCubesResearch.Dec26AnalyticFullList.integer_pair_of_square
#print axioms ThreeCubesResearch.Dec26AnalyticFullList.integer_pair_iff_square
