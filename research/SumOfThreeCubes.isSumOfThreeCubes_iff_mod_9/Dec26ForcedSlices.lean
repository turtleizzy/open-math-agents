import Dec26DyadicObstruction
import FixedCoordinateLocal

/-! A family with rational points of denominator two, integral points over
every local ring, and no rational pair integral at two. -/

namespace ThreeCubesResearch.ForcedSlices
open DyadicNorm NormAtTwo

theorem local_residual (k : ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ x y : ℤ_[p], x^3+y^3=residual k := by
  apply FixedCoordinateLocal.local_pair
  · left;unfold NormAtTwo.residual;omega
  · have test : ∀ u : ZMod 7, 16+27*u^6≠3 ∧ 16+27*u^6≠4 := by decide +kernel
    unfold NormAtTwo.residual
    push_cast
    exact test _

theorem unbounded (B : ℤ) : ∃ D : ℤ, B<D ∧ D%9=7 ∧ ¬2∣D ∧
    (∃ a b : ℤ, (a/2:ℚ)^3+(b/2:ℚ)^3=D) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ∃ x y : ℤ_[p], x^3+y^3=D) ∧
    (∀ x y : ℚ, x^3+y^3=D → 2∣x.den ∧ 2∣y.den) := by
  let k := 2*|B|+1
  have hp : 1≤k := by unfold k; have := abs_nonneg B; omega
  have hk : ¬2∣k := by unfold k;omega
  have hb : B<k := by unfold k; have := le_abs_self B; have := abs_nonneg B; omega
  refine ⟨residual k, ?_, ?_, ?_, ?_, fun p _ => local_residual k p,
    fun _ _ => forced_halves k hk⟩
  · have h6 : k≤k^6 := le_self_pow₀ hp (by decide)
    unfold NormAtTwo.residual
    omega
  · unfold NormAtTwo.residual;omega
  · have : ¬2∣k^6 := fun h => hk (Int.prime_two.dvd_of_dvd_pow h)
    unfold NormAtTwo.residual; omega
  · refine ⟨4+3*k^3,4-3*k^3,?_⟩
    push_cast
    exact half_pair k

private theorem good_prime {p : ℕ} (hp : p.Prime) (form : Principal p) : Supported p := by
  intro q hq _ dv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.ofNat_dvd.mp dv)
  exact form

theorem at114 :
    (41/6:ℚ)^3+(31/6:ℚ)^3+(-7)^3=114 ∧
    (∀ x y : ℚ, x^3+y^3+(-7)^3=114 → 2∣x.den ∧ 2∣y.den) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ∃ x y : ℤ_[p], x^3+y^3+(-7)^3=114) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro x y h
    have hg := good_prime (by norm_num : Nat.Prime 457) ⟨5,4,by norm_num⟩
    apply both_even hg (by decide) (by decide)
    push_cast; linarith
  · intro p _
    obtain ⟨x,y,h⟩ := FixedCoordinateLocal.local_pair 457 (by decide) (by decide +kernel) p
    exact ⟨x,y,by rw [h];norm_num⟩

theorem at627 :
    (19/2:ℚ)^3+(-11/2:ℚ)^3+(-4)^3=627 ∧
    (∀ x y : ℚ, x^3+y^3+(-4)^3=627 → 2∣x.den ∧ 2∣y.den) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ∃ x y : ℤ_[p], x^3+y^3+(-4)^3=627) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro x y h
    have hg := good_prime (by norm_num : Nat.Prime 691) ⟨4,5,by norm_num⟩
    apply both_even hg (by decide) (by decide)
    push_cast; linarith
  · intro p _
    obtain ⟨x,y,h⟩ := FixedCoordinateLocal.local_pair 691 (by decide) (by decide +kernel) p
    exact ⟨x,y,by rw [h];norm_num⟩

end ThreeCubesResearch.ForcedSlices
