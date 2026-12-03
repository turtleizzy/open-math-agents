import MixedResolventGoodPlaces
import MixedResolventPrimeCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A single integer first coordinate permits local integral chord
parameters at every finite prime, on every level congruent to ±3 modulo 9. -/
namespace ThreeCubesResearch.MixedResolventEverywhere
open MixedResolventSmallPlaces MixedResolventGoodPlaces MixedResolventPrimeCoordinates

private theorem at_real (n m : ℝ) : Fiber n m := by
  let b := (n-m^3)/2
  have cube : ∃ u : ℝ, u^3=b := by
    by_cases h : 0≤b
    · exact ⟨b^((3:ℝ)⁻¹),Real.rpow_inv_natCast_pow h (by decide : 3≠0)⟩
    · refine ⟨-((-b)^((3:ℝ)⁻¹)),?_⟩
      have e := Real.rpow_inv_natCast_pow (show 0≤ -b by linarith) (by decide : 3≠0)
      linear_combination -e
  obtain ⟨u,hu⟩ := cube
  exact ⟨u,0,by unfold f;dsimp [b] at hu;linear_combination 2*hu⟩

private theorem dyadic {n m : ℤ} {q B : ℕ} (c : Coordinate n B q m) :
    Fiber (n:ℤ_[2]) (m:ℤ_[2]) := by
  rcases Int.even_or_odd n with hn|hn
  · obtain ⟨t,ht,odd⟩ := (c.even_case hn).2
    obtain ⟨k,e⟩ := fixed_two_even (n:ℤ_[2]) (t:ℤ_[2])
      (by simpa using hn.intCast_zmod_two) (by simpa using odd.intCast_zmod_two)
    exact ⟨1,k,by simpa [ht] using e⟩
  · obtain ⟨u,e⟩ := fixed_two_odd (n:=(n:ℤ_[2])) (m:=(m:ℤ_[2]))
      (by simpa using hn.intCast_zmod_two) (by simpa using (c.odd_case hn).2.1.intCast_zmod_two)
    exact ⟨u,1,e⟩

private theorem triadic {n m : ℤ} {q B : ℕ} (h : n%9=3 ∨ n%9=6) (c : Coordinate n B q m) :
    Fiber (n:ℤ_[3]) (m:ℤ_[3]) := by
  obtain ⟨u,e⟩ := fixed_three_hard (n:=(n:ℤ_[3])) (m:=(m:ℤ_[3])) (by
    rcases h with h|h
    · left
      constructor
      · rw [red9,map_intCast,← ZMod.intCast_mod n 9]
        change ((n%9:ℤ):ZMod 9)=3
        rw [h];rfl
      · simpa [sigma,h] using c.sign3
    · right
      constructor
      · rw [red9,map_intCast,← ZMod.intCast_mod n 9]
        change ((n%9:ℤ):ZMod 9)=6
        rw [h];rfl
      · simpa [sigma,h] using c.sign3)
  exact ⟨u,0,e⟩

theorem finite_place {n m : ℤ} {q B : ℕ} (hard : n%9=3 ∨ n%9=6) (c : Coordinate n B q m)
    (p : ℕ) [Fact p.Prime] : Fiber (n:ℤ_[p]) (m:ℤ_[p]) := by
  have prime : p.Prime := Fact.out
  by_cases p2 : p=2
  · subst p;exact dyadic c
  by_cases p3 : p=3
  · subst p;exact triadic hard c
  have five : 5≤p := by
    by_contra! small
    interval_cases p <;> simp_all <;> revert prime <;> decide
  by_cases divides : (m:ZMod p)=0
  · have eq := c.prime_of_dvd p prime five ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp divides)
    subst p
    exact ramified_inert five c.inert n m divides
      (fun z => c.not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp z))
  by_cases p5 : p=5
  · subst p;exact unit_five n m divides
  by_cases p7 : p=7
  · subst p;exact (unit_seven_iff n m divides).2 c.seven.2
  apply unit_large _ n m divides
  by_contra! small
  interval_cases p <;> simp_all <;> revert prime <;> decide

theorem everywhere (n : ℤ) (B : ℕ) (hard : n%9=3 ∨ n%9=6) :
    ∃ q m, Coordinate n B q m ∧ Fiber (n:ℝ) (m:ℝ) ∧
      ∀ (p : ℕ) [Fact p.Prime], Fiber (n:ℤ_[p]) (m:ℤ_[p]) := by
  obtain ⟨q,m,c⟩ := exists_coordinate n B hard
  exact ⟨q,m,c,at_real n m,finite_place hard c⟩

end ThreeCubesResearch.MixedResolventEverywhere
