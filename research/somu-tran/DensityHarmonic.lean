import DensityTail

namespace SomuTran.Density

private theorem half_le_log_one_add {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    t/2 ≤ Real.log (1+t) := by
  have hpos : 0 < 1+t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hlog
  have hbound : (1+t)⁻¹ ≤ 1 - t/2 := by
    rw [inv_eq_one_div,div_le_iff₀ hpos]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr h1)]
  linarith

/-- A reciprocal sum over good primes supplies the integer product inflation needed
for every practical scale. -/
theorem mass_of_reciprocals {s : ℕ} (hs : 0 < s) (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, 0 < p) (h : 2*Real.log (18*(s:ℝ)) ≤ ∑ p ∈ Q,1/(p:ℝ)) :
    18*s*(∏ p ∈ Q,p) ≤ ∏ p ∈ Q,(p+1) := by
  have hpos (p) (hmem : p∈Q) : 0 < (p:ℝ) := by exact_mod_cast hp p hmem
  have hge (p) (hmem : p∈Q) : 1 ≤ (p:ℝ) := by exact_mod_cast hp p hmem
  have hlog (p) (hmem : p∈Q) : (1/(p:ℝ))/2 ≤ Real.log (((p:ℝ)+1)/p) := by
    have hlt := hpos p hmem
    rw [add_div,div_self hlt.ne']
    exact half_le_log_one_add (by positivity) ((div_le_one hlt).2 (hge p hmem))
  have hsbound := Finset.sum_le_sum hlog
  rw [← Finset.sum_div] at hsbound
  have hrpos (p) (hmem : p∈Q) : 0 < ((p:ℝ)+1)/p := div_pos (by positivity) (hpos p hmem)
  have hfpos : 0 < ∏ p ∈ Q,((p:ℝ)+1)/p := Finset.prod_pos hrpos
  have hprod : 18*(s:ℝ) ≤ ∏ p ∈ Q,((p:ℝ)+1)/p := by
    apply (Real.log_le_log_iff (by positivity) hfpos).1
    rw [Real.log_prod (fun p hp => (hrpos p hp).ne')]
    linarith
  rw [Finset.prod_div_distrib] at hprod
  have hh := (le_div_iff₀ (Finset.prod_pos hpos)).1 hprod
  exact (Nat.cast_le (α:=ℝ)).mp (by push_cast;exact hh)

/-- The checked deterministic implication in the reciprocal-sum formulation.
The constant 18 uses the factor-three maximum step between consecutive base moduli. -/
theorem representations_of_reciprocals {s n y : ℕ} (hs : 4 ≤ s)
    (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hq : ∀ p ∈ Q, Good s n p ∧ p ≤ y)
    (hlo : 2*s*(3*y*∏ p ∈ Q,p)^2 < n)
    (h : 2*Real.log (18*(s:ℝ)) ≤ ∑ p ∈ Q,1/(p:ℝ)) :
    ∃ K : Finset ℕ, 2^Q.card ≤ K.card ∧
      ∀ k ∈ K, ∃ p : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+Nat.polygonalNumber s k :=
  positive_practical_representations hs h0 h4 hy Q hq hlo
    (mass_of_reciprocals (by omega) Q (fun p hp => (hq p hp).1.1.pos) h)

end SomuTran.Density

#print axioms SomuTran.Density.representations_of_reciprocals
