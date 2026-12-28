import Dec28SiftSix

/-! A single short interval avoids every common prime of the two moving masses. -/
namespace ThreeCubesResearch.IntervalSift

open Finset CubicBalance
variable {K n b B : ℤ}

theorem avoid (small : 210∣K) (bk : K∣b) (ne : B≠0) (n a : ℤ) :
    ∃ x : ℤ, a≤x ∧ x≤a+28^B.natAbs.primeFactors.card ∧
      IsCoprime B (mass n (1+K*x) b) := by
  let s := B.natAbs.primeFactors.filter (fun p : ℕ => ¬(p:ℤ)∣K)
  have v : Valid (bad n K b) s := by
    intro p h
    obtain ⟨m,hp⟩ := mem_filter.mp h
    have pp := (Nat.mem_primeFactors.mp m).1
    refine ⟨pp,?_,bad_card pp hp n b⟩
    by_contra! l
    have w : ∀ q : Fin 8, (q:ℕ).Prime → ((q:ℕ):ℤ)∣210 := by decide +kernel
    exact hp (dvd_trans (w ⟨p,by omega⟩ pp) small)
  obtain ⟨x,l,r,hx⟩ := hit v a
  refine ⟨x,l,r.trans (add_le_add_right
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤28) (card_filter_le ..)) _),?_⟩
  apply CRSplit.coprime_of_prime
  intro p pp pd
  by_cases k : (p:ℤ)∣K
  · have t : (1:ℤ) ≡ 1+K*x [ZMOD p] := by
      exact Int.modEq_iff_dvd.mpr (by simpa using dvd_mul_of_dvd_left k x)
    have z : (0:ℤ) ≡ b [ZMOD p] := Int.modEq_iff_dvd.mpr (by simpa using dvd_trans k bk)
    have one : (1:ℤ) ≡ mass n (1+K*x) b [ZMOD p] := by
      simpa [mass] using (t.pow 6).add ((z.pow 6).mul_left (27*n^2))
    intro e
    exact pp.not_dvd_one (by exact_mod_cast one.dvd_iff.mpr e)
  have hp : p ∈ s := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨pp,Int.natCast_dvd.mp pd,Int.natAbs_ne_zero.mpr ne⟩,k⟩
  exact fun u => hx p hp ((bad_mem pp n K b x).mpr u)

#print axioms avoid

end ThreeCubesResearch.IntervalSift
