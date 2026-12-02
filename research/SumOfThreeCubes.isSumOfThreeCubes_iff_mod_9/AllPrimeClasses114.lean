import PrimeClasses114
import GoodPrimeProgressions
import SplitBadPrime114

/-! Every invertible arithmetic progression contains arbitrarily large
prime twists of 114 that are sums of three cubes, assuming the translated
binary-cubic prime-values theorem. The finite-field and congruence
computations in the implication are checked in Lean. -/
namespace ThreeCubesResearch.AllPrimeClasses114

open CubicPath CubicValueCRT PrimeFamilies114 GoodPrimeProgressions SumOfThreeCubes

private theorem data_agree (i : Fin 9) : family i = SplitBadPrime114.coefficients i := by
  fin_cases i <;> rfl

/-- Each unit residue modulo each positive modulus is attained by at least
one of the nine explicit binary cubics. -/
theorem all_units (M : ℕ) (hm : M≠0) (r : ℤ) (hr : IsCoprime (M:ℤ) r) :
    ∃ i : Fin 9, Represents (family i) r M := by
  obtain ⟨i,h3,h7⟩ := PrimeClasses114.exceptional_primes r
  refine ⟨i,of_local hm hr ?_⟩
  intro p hp hd
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have cp : IsCoprime (p:ℤ) r := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.cast_mul] at hr
    exact hr.of_mul_left_left
  have hunit := pr.coprime_iff_not_dvd.1 cp
  by_cases e3 : p=3
  · subst p; exact h3 hunit
  rw [if_neg e3]
  by_cases e7 : p=7
  · subst p; exact h7 hunit
  have cf := certified i
  by_cases inertprime : p%3=2
  · exact inert cf.2.1 hp inertprime cp
  have nonmultiple : ¬3∣p := fun h => e3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
  have hm3 : p%3=1 := by omega
  have hlarge : 11≤p := by
    by_contra! hl
    interval_cases p <;> contradiction
  by_cases singular : (p:ℤ)∣disc (family i)
  · let : Fact p.Prime := ⟨hp⟩
    have hd' : p ∣ (SplitBadPrime114.discriminant (SplitBadPrime114.coefficients i)).natAbs := by
      rw [data_agree i] at singular
      change p ∣ (disc (SplitBadPrime114.coefficients i)).natAbs
      simpa using Int.natAbs_dvd_natAbs.2 singular
    have cov := SplitBadPrime114.covers_of_mem (SplitBadPrime114.mem_of_dvd_discriminant hp hm3 e7 hd')
    have hnon := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).not.mpr hunit
    obtain ⟨x,y,hw⟩ := cov r hnon
    apply represents_field
    exact ⟨x,y,by rw [data_agree]; exact hw⟩
  · exact nonsingular hp hlarge singular hunit

/-- For the integer target 114, the residue class of the prime twist can
be prescribed modulo an arbitrary positive integer. -/
theorem prime_twists (pv : PrimeDenominatorClasses.TranslatedPrimeValues)
    {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧ IsSumOfThreeCubes ((p:ℤ)^3*114) := by
  obtain ⟨i,u,v,hd⟩ := all_units M hm r hr
  obtain ⟨ha,hcop,hirr,repr⟩ := certified i
  obtain ⟨p,x,y,hp,hl,hclass,he⟩ := PrimeDenominatorClasses.prime_at_residue pv ha hcop hirr
    M hm u v (transfer_coprime hr hd) L
  have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 hd
  push_cast at eqn
  exact ⟨p,hp,hl,hclass.trans (sub_eq_zero.1 eqn).symm,he ▸ repr x y⟩

end ThreeCubesResearch.AllPrimeClasses114
