import Dec28DoubleClasses

/-! A subpolynomial interval controls the common prime factors of an Eisenstein difference. -/
namespace ThreeCubesResearch.CubicBalance

open EisensteinResidual QuadraticAlgebra ResidualTransfer IntervalSift Finset
variable {n y L K x : ℤ} {B : Eis}

theorem disk_rel (n x : ℤ) (h : Rel K B 0) (dy : K∣y) :
    Rel K (D n ⟨1+K*x,y⟩ B) 1 := by
  have t : Rel K (⟨1+K*x,y⟩:Eis) 1 := by
    refine ⟨Int.modEq_iff_dvd.mpr ⟨-x,?_⟩,Int.modEq_iff_dvd.mpr ?_⟩
    · simp
    simpa using dy
  simpa [D] using t.D h n

theorem disk_sieve (sm : 210∣K) (h : Rel K B 0) (dy : K∣y)
    (ne : L≠0) (n a : ℤ) :
    ∃ x : ℤ, a≤x ∧ x≤a+28^L.natAbs.primeFactors.card ∧
      IsCoprime L (D n ⟨1+K*x,y⟩ B).norm := by
  let s := L.natAbs.primeFactors.filter (fun p : ℕ => ¬(p:ℤ)∣K)
  have v : Valid (diskBad n y K B) s := by
    intro p h
    obtain ⟨m,hp⟩ := mem_filter.mp h
    have pp := (Nat.mem_primeFactors.mp m).1
    have gt : 7<p := by
      by_contra! l
      have w : ∀ q : Fin 8, (q:ℕ).Prime → ((q:ℕ):ℤ)∣210 := by decide +kernel
      exact hp (dvd_trans (w ⟨p,by omega⟩ pp) sm)
    exact ⟨pp,gt,disk_card pp (by omega) hp n y B⟩
  obtain ⟨x,l,r,hx⟩ := hit v a
  refine ⟨x,l,r.trans (add_le_add_right
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤28) (card_filter_le ..)) _),?_⟩
  apply CRSplit.coprime_of_prime
  intro p pp pd
  by_cases k : (p:ℤ)∣K
  · have e := ((disk_rel n x h dy).norm.of_dvd k)
    rw [map_one] at e
    exact fun q => pp.not_dvd_one (by exact_mod_cast e.dvd_iff.mp q)
  have hp : p ∈ s := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨pp,Int.natCast_dvd.mp pd,Int.natAbs_ne_zero.mpr ne⟩,k⟩
  exact fun u => hx p hp ((disk_mem pp n y K x B).mpr u)

#print axioms disk_sieve

end ThreeCubesResearch.CubicBalance
