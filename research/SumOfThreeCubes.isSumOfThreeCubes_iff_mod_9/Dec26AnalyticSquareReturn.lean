import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The fixed-level character sum tests a single integer square at an odd
squarefree pair sum d coprime to three. This is the integral return. -/
namespace ThreeCubesResearch.Dec26AnalyticSquareReturn

def disc (n d x : ℤ) : ℤ := 3*d*(4*(n-x^3)-d^3)

theorem square_iff_integer_companions (n d x : ℤ) (hd : Odd d)
    (hs : Squarefree (3*d)) :
    (∃ t : ℤ, disc n d x = t^2) ↔
      ∃ y z : ℤ, y+z=d ∧ x^3+y^3+z^3=n := by
  constructor
  · rintro ⟨t, ht⟩
    change 3*d*(4*(n-x^3)-d^3)=t^2 at ht
    have hdiv : 3*d ∣ t := (hs.dvd_pow_iff_dvd two_ne_zero).mp ⟨_, ht.symm⟩
    obtain ⟨u, rfl⟩ := hdiv
    have hne : 3*d ≠ 0 := hs.ne_zero
    have h : 4*(n-x^3)-d^3=3*d*u^2 := by
      apply mul_left_cancel₀ hne
      linear_combination ht
    obtain ⟨b, rfl⟩ := hd
    obtain ⟨c, hc | hc⟩ := Int.even_or_odd' u
    · rw [hc] at h
      ring_nf at h
      omega
    · refine ⟨b+c+1,b-c, by ring, ?_⟩
      rw [hc] at h
      apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
      linear_combination -h
  · rintro ⟨y,z,rfl,hn⟩
    refine ⟨3*(y+z)*(y-z), ?_⟩
    rw [← hn]
    unfold disc
    ring

end ThreeCubesResearch.Dec26AnalyticSquareReturn
#print axioms ThreeCubesResearch.Dec26AnalyticSquareReturn.square_iff_integer_companions
