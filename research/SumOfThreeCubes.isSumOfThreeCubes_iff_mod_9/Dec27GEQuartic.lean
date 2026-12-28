import Dec26AnalyticFullList
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Decoding a quartic square in the two independent row variables. -/
namespace ThreeCubesResearch.Dec27GE.Quartic

theorem recover (d z n w : ℤ) (hs : Squarefree d) (hc : IsCoprime d 6)
    (h : w^2 = 3*d*(4*(n-z^3)-d^3)) :
    ∃ x y : ℤ, x+y=d ∧ x^3+y^3+z^3=n := by
  have hd : d ∣ w := by
    apply (hs.dvd_pow_iff_dvd (show (2:ℕ) ≠ 0 by decide)).mp
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_left d 3) _
  have h₃ : (3:ℤ) ∣ w := by
    apply Int.prime_three.dvd_of_dvd_pow (n := 2)
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_right 3 d) _
  obtain ⟨a,b,hab⟩ := hc
  have hc₃ : IsCoprime d 3 := ⟨a,2*b,by linear_combination hab⟩
  have hc₂ : IsCoprime d 2 := ⟨a,3*b,by linear_combination hab⟩
  have hc₄ : IsCoprime 4 d := by
    rw [show (4:ℤ) = 2^2 by decide]
    exact hc₂.symm.pow_left
  obtain ⟨v,hv⟩ := hc₃.symm.mul_dvd h₃ hd
  have he : 3*d*v^2 = 4*(n-z^3)-d^3 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (3:ℤ) ≠ 0 by decide) hs.ne_zero)
    rw [hv] at h
    linear_combination h
  have hp : v^2 ≡ d^2 [ZMOD 4] := by
    apply Int.modEq_iff_dvd.mpr
    apply hc₄.dvd_of_dvd_mul_left
    exact ⟨n-z^3-d*v^2,by linear_combination he⟩
  obtain ⟨x,y,hxy,_,hl⟩ :=
    Dec26AnalyticFullList.integer_pair_of_square z d v n hp he
  exact ⟨x,y,hxy,by linear_combination hl⟩

theorem impossible (d z n w : ℤ) (hs : Squarefree d) (hc : IsCoprime d 6)
    (hi : ¬ d ∣ n-z^3) : w^2 ≠ 3*d*(4*(n-z^3)-d^3) := by
  intro hw
  obtain ⟨x,y,hxy,hl⟩ := recover d z n w hs hc hw
  apply hi
  exact ⟨x^2-x*y+y^2,by linear_combination -hl + (x^2-x*y+y^2)*hxy⟩

#print axioms recover
#print axioms impossible

end ThreeCubesResearch.Dec27GE.Quartic
