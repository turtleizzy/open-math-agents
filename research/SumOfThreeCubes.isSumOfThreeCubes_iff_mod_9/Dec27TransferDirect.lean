import Dec27TransferSpectrum
import PrimitiveCubicValues

/-! A cofactor chosen before all future requests for divisors of the norm. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P Q M N k m j : ℕ} {b Y d T H K : ℤ} {A : Eis}

theorem directed_choice {R : ℤ → ℕ → Prop}
    (h : ∀ m : ℕ, Good b P m → ∃ d : ℤ, 0<d ∧ d≤K ∧ R d m) :
    ∃ d : ℤ, 0<d ∧ d≤K ∧ ∀ m : ℕ, Good b P m →
      ∃ j : ℕ, Good b P j ∧ m∣j ∧ R d j := by
  classical
  let I := ↥(Finset.Icc 1 K)
  by_contra hn
  have bad (i : I) : ∃ m : ℕ, Good b P m ∧ ∀ j : ℕ, Good b P j → m∣j → ¬R i.val j := by
    obtain ⟨hi,hk⟩ := Finset.mem_Icc.mp i.property
    have w : ¬∀ m : ℕ, Good b P m → ∃ j : ℕ, Good b P j ∧ m∣j ∧ R i.val j :=
      fun t => hn ⟨i.val,by omega,hk,t⟩
    push Not at w
    exact w
  choose a ha f using bad
  have g : Good b P (↑(∏ i, a i):ℤ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_induction _ (Good b P) (fun _ _ => Good.mul) (Good.one _ _)
      (fun i _ => ha i)
  obtain ⟨d,hd,hk,w⟩ := h _ g
  let i : I := ⟨d,Finset.mem_Icc.mpr ⟨by omega,hk⟩⟩
  exact f i _ g (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) w

theorem Spectrum.reduce (hz : j≠0) (hdiv : m∣j) (s : Spectrum b Q M j k Y d T H A) :
    Spectrum b Q M m k Y d T H A := by
  intro t ct D
  obtain ⟨v,hv,ev⟩ := PrimitiveCubicValues.unit_lift
    (pow_ne_zero (k+1) hz) (pow_dvd_pow_of_dvd hdiv (k+1))
    (show IsCoprime (↑(m^(k+1)):ℤ) t by rw [Int.natCast_pow];exact ct.pow_left)
  rw [Int.natCast_pow] at hv ev
  have cv := hv.of_isCoprime_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero k))
  obtain ⟨C,hc,nc,dc,e,hh⟩ := s v cv D
  exact ⟨C,hc,nc,dc,(e.of_dvd (pow_dvd_pow_of_dvd (by exact_mod_cast hdiv) _)).trans ev,hh⟩

#print axioms directed_choice
#print axioms Spectrum.reduce

end ThreeCubesResearch.ResidualTransfer
