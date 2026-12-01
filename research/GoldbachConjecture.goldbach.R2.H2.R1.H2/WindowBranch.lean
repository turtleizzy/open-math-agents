import FiniteWindow

/-!
# Certifying all inputs of a window from residue-class maxima

For a branch modulus `B`, the residue of `n` modulo `B` restricts the
admissible prime-sum bin modulo each `d`. Only the residue modulo `gcd d B`
is relevant to that restriction. Thus a single bound for each pair
`(d, residue modulo gcd d B)` suffices.
-/

namespace GoldbachFinite
open Finset

/-- A uniform superset of the active moduli for even inputs in `[L,U]`. -/
def branchModuli (L U : ℕ) : Finset ℕ :=
  (Icc 2 (Nat.sqrt (U / L.sqrt.sqrt))).filter (fun d => Odd d ∧ Squarefree d)

theorem active_subset_branchModuli {L n U : ℕ} (h4 : 4 ≤ L) (hL : L ≤ n)
    (hU : n ≤ U) (he : Even n) : active n ⊆ branchModuli L U := by
  intro d hd
  obtain ⟨hi, hc, hd2, hsq⟩ := mem_filter.mp hd
  have hden : L.sqrt.sqrt ≤ n.sqrt.sqrt := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hL)
  have hpos : 0 < L.sqrt.sqrt := Nat.sqrt_pos.2 (Nat.sqrt_pos.2 (by omega))
  have hcut := Nat.sqrt_le_sqrt (Nat.div_le_div hU hden hpos.ne')
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd2, (mem_Icc.mp hi).2.trans hcut⟩,
    Nat.coprime_two_right.1 (hc.of_dvd_right he.two_dvd), hsq⟩

/-- Finite row bounds for the coprime bins and a budget for each residue modulo
`B` imply the complete progression error bound throughout this window. -/
theorem finite_branch_certify {L U B : ℕ} (h4 : 4 ≤ L) (hU : U ≤ 1000000) (hB : 0<B)
    (M : ℕ → ℕ → ℕ)
    (hrows : ∀ d ∈ branchModuli L U, ∀ a < d, a.Coprime d →
      let A := histSum (L-2) d a
      let Z := histSum (U-2) d a
      let c := M d (a % (d.gcd B))
      U*scale + d.totient*logHi U ≤ d.totient*(6931*(A/packBase)+c) ∧
      d.totient*(6932*(Z/packBase + Z%packBase)) ≤ L*scale + d.totient*c)
    (hbudget : ∀ r < B, 5*(∑ d ∈ branchModuli L U, logHi d*M d (r % (d.gcd B))) ≤ L*scale^2)
    {n : ℕ} (hL : L≤n) (hnU : n≤U) (he : Even n) : filteredWeight n ≤ (1/5:ℝ)*n := by
  have hsub := active_subset_branchModuli h4 hL hnU he
  apply finite_window_certify (h4.trans hL) he hL hnU hU (fun d _ => M d (n % (d.gcd B)))
  · intro d hd
    obtain ⟨_, hc, hd2, _⟩ := mem_filter.mp hd
    have hcop : (n%d).Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
      exact hc
    simpa only [Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left d B)] using
      hrows d (hsub hd) (n%d) (Nat.mod_lt _ (by omega)) hcop
  · have h := hbudget (n%B) (Nat.mod_lt _ hB)
    simp only [Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right _ B)] at h
    exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)).trans
      (h.trans (Nat.mul_le_mul_right _ hL))

end GoldbachFinite

#print axioms GoldbachFinite.finite_branch_certify
