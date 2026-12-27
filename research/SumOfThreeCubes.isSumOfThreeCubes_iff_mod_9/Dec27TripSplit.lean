import Dec27TripBounds
import InertPrimeCancellation

/-! Prime divisors of a primitive denominator in the norm equation. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

private theorem at_two {v u : ℤ} (he : (8:ℤ)∣v^2+3*u^2) : 2∣u := by
  have q : ∀ x y : ZMod 8, x^2+3*y^2=0 → 2*y^2=0 := by decide
  have e : (8:ℤ)∣2*u^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by
    push_cast
    exact q v u (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr he))
  apply (Int.pow_dvd_pow_iff two_ne_zero).mp
  obtain ⟨w,hw⟩ := e
  exact ⟨w,by linarith only [hw]⟩

private theorem at_three {v u : ℤ} (he : (9:ℤ)∣v^2+3*u^2) : 3∣u := by
  have q : ∀ x y : ZMod 9, x^2+3*y^2=0 → y^2=0 := by decide
  have e : (9:ℤ)∣u^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by
    push_cast
    exact q v u (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr he))
  exact (Int.pow_dvd_pow_iff two_ne_zero).mp e

theorem split_norm {p : ℕ} {v u : ℤ} (hp : p.Prime)
    (hu : ¬ (p:ℤ) ∣ u) (he : (p:ℤ)^3 ∣ v^2+3*u^2) : p%3=1 := by
  by_cases h2 : p=2
  · subst p
    exact (hu (at_two he)).elim
  by_cases h3 : p=3
  · subst p
    exact (hu (at_three (dvd_trans (show (9:ℤ)∣(3:ℤ)^3 by decide) he))).elim
  have h0 : p%3≠0 := by
    intro hz
    exact h3 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)).resolve_left (by decide)).symm
  by_contra bad
  let : Fact p.Prime := ⟨hp⟩
  have hn : (p:ℤ)∣v^2+3*u^2 := dvd_trans (dvd_pow_self _ (by decide : 3≠0)) he
  have hf : (v:ZMod p)^2+3*u^2=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hn
  have eq : (v:ZMod p)+3*u=v-3*u :=
    (InertPrimeCancellation.cube_bijective (show p%3=2 by omega)).injective
      (by linear_combination 18*(u:ZMod p)*hf)
  have hd : (p:ℤ)∣6*u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
    push_cast;linear_combination eq)
  have h6 := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_right hu
  have hs : p ∣ 2*3 := by exact_mod_cast (show (p:ℤ) ∣ 2*3 from h6)
  rcases hp.dvd_mul.mp hs with hl|hr
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hl)
  exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hr)

#print axioms split_norm

end Return
end ThreeCubesResearch.NormPell.Trip
