import Dec27IDSmooth

/-! A lift at both growing primes, for the same integer pair sum and the same
third summand at all powers. -/
namespace ThreeCubesResearch.RayConic
open GUCone.Approx

variable {U w H S s n m X z : ℤ}

theorem lift (hc : IsCoprime U w) (hv : U ∣ H) (i : ℕ) :
    ∃ v : ℤ, U ∣ v ∧ U^(i+1) ∣ H-v*(v+w) := by
  induction i with
  | zero => exact ⟨0,dvd_zero _,by simpa using hv⟩
  | succ i ih =>
    obtain ⟨v,hv',a,ha⟩ := ih
    have cu : IsCoprime U (2*v+w) := by
      obtain ⟨c,hc'⟩ := hv'
      exact coprime_mod (Int.modEq_iff_dvd.mpr ⟨-2*c,by linear_combination -2*hc'⟩) hc
    obtain ⟨u,hu⟩ := inverse_mod cu
    obtain ⟨b,hb⟩ := hu.dvd
    refine ⟨v+U^(i+1)*a*u,dvd_add hv'
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _),
      a*b-U^i*a^2*u^2,?_⟩
    simp only [pow_succ U (i+1),pow_succ U i] at *
    linear_combination ha+U^i*U*a*hb

theorem all_powers (hu : IsCoprime U (2*n)) (hs : U ∣ s)
    (hv : 3*U*s ∣ n-S^3) (i : ℕ) :
    ∃ x : ℤ, x^3+(s-x)^3+(S-s)^3 ≡ n [ZMOD U^i] := by
  obtain ⟨b,hb⟩ := hs
  obtain ⟨c,hc⟩ := hv
  have h3 : IsCoprime U (S^3) :=
    coprime_mod (Int.modEq_iff_dvd.mpr ⟨3*s*c,by linear_combination hc⟩)
      hu.of_mul_right_right
  have hco : IsCoprime U (2*S-s) := by
    have hh := hu.of_mul_right_left.mul_right
      (h3.of_isCoprime_of_dvd_right (dvd_pow_self S (by decide : 3≠0)))
    exact coprime_mod (Int.modEq_iff_dvd.mpr ⟨b,by linear_combination hb⟩) hh
  obtain ⟨v,_,k,hk⟩ := lift hco (dvd_mul_right U c) i
  refine ⟨S+v,Int.modEq_iff_dvd.mpr ⟨3*s*k*U,?_⟩⟩
  rw [pow_succ] at hk
  linear_combination hc+3*s*hk

theorem combine (hmu : IsCoprime m U) (hsm : s ≡ 1 [ZMOD m]) (hz : S-s ≡ z [ZMOD m])
    (hm : X^3+(1-X)^3+z^3 ≡ n [ZMOD m])
    (hu : IsCoprime U (2*n)) (hs : U ∣ s)
    (hv : 3*U*s ∣ n-S^3) (i : ℕ) :
    ∃ x : ℤ, x^3+(s-x)^3+(S-s)^3 ≡ n [ZMOD m*U^i] := by
  obtain ⟨x,hx⟩ := all_powers hu hs hv i
  have co : IsCoprime m (U^i) := hmu.pow_right
  obtain ⟨y,h1,h2⟩ := crt co X x
  refine ⟨y,(Int.modEq_and_modEq_iff_modEq_mul
    (Int.isCoprime_iff_nat_coprime.mp co)).mp ⟨?_,?_⟩⟩
  · exact (((h1.pow 3).add ((hsm.sub h1).pow 3)).add (hz.pow 3)).trans hm
  · exact (((h2.pow 3).add ((Int.ModEq.refl s |>.sub h2).pow 3)).add
      (Int.ModEq.refl _)).trans hx

#print axioms combine
end ThreeCubesResearch.RayConic
