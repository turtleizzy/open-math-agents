import Mathlib

/-! A local divisibility estimate from high contact in an integral chart. -/
namespace ThreeCubesResearch.IX.JetPrime

open Polynomial Finset

private def cost (p n t : ℕ) (F : ℤ[X]) (i : ℕ) : ℕ :=
  n * padicValInt p (F.coeff i) + t * i

private lemma first_min (p n t : ℕ) (F : ℤ[X]) (i : ℕ) (hi : F.coeff i ≠ 0) :
    ∃ j : ℕ, F.coeff j ≠ 0 ∧
       (∀ k, F.coeff k ≠ 0 → cost p n t F j ≤ cost p n t F k) ∧
        ∀ k, F.coeff k ≠ 0 → k < j → cost p n t F j < cost p n t F k := by
  classical
  have ex : ∃ w, ∃ k, F.coeff k ≠ 0 ∧ cost p n t F k = w :=
    ⟨_, i, hi, rfl⟩
  have aux := Nat.find_spec ex
  obtain ⟨hj, hje⟩ := Nat.find_spec aux
  refine ⟨Nat.find aux, hj, ?_, ?_⟩
  · intro k hk
    rw [hje]
    exact Nat.find_min' ex ⟨k, hk, rfl⟩
  · intro k hk hk'
    rw [hje]
    exact lt_of_le_of_ne (Nat.find_min' ex ⟨k, hk, rfl⟩)
      (fun he => (Nat.find_min aux hk') ⟨hk, he.symm⟩)


/-- If the first n coefficients of UZ vanish modulo p^t, every pair of
nonzero coefficients obeys the weight-t/n lower bound. -/
theorem product_charge {p n t : ℕ} [Fact p.Prime] {U Z : ℤ[X]}
    (h : ∀ k < n, (p : ℤ) ^ t ∣ (U * Z).coeff k)
    {r s : ℕ} (hr : U.coeff r ≠ 0) (hs : Z.coeff s ≠ 0) :
    n * t ≤ n * (padicValInt p (U.coeff r) + padicValInt p (Z.coeff s)) + t * (r+s) := by
  obtain ⟨i, hi, hi₁, hi₂⟩ := first_min p n t U r hr
  obtain ⟨j, hj, hj₁, hj₂⟩ := first_min p n t Z s hs
  have aux (k l : ℕ) : cost p n t U k + cost p n t Z l =
      n * (padicValInt p (U.coeff k) + padicValInt p (Z.coeff l)) + t * (k+l) := by
    unfold cost
    ring
  rw [← aux]
  refine le_trans ?_ (Nat.add_le_add (hi₁ r hr) (hj₁ s hs))
  rw [aux]
  by_contra! low
  let e := padicValInt p (U.coeff i) + padicValInt p (Z.coeff j)
  have et : e < t := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ _) low)
  have lt : i+j < n := Nat.lt_of_mul_lt_mul_left (show t * (i+j) < t * n by
    rw [mul_comm t n]
    exact lt_of_le_of_lt (Nat.le_add_left _ _) low)
  have hd := dvd_trans (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt et)) (h _ lt)
  let f := fun x : ℕ × ℕ => U.coeff x.1 * Z.coeff x.2
  let d := HasAntidiagonal.antidiagonal (i+j)
  have hm : (i,j) ∈ d := HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hsum : (p : ℤ)^(e+1) ∣ ∑ x ∈ d.erase (i,j), f x := by
    apply Finset.dvd_sum
    rintro ⟨k,l⟩ hkl
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp hkl
    have hkl : k+l = i+j := HasAntidiagonal.mem_antidiagonal.mp he
    change (p : ℤ)^(e+1) ∣ U.coeff k * Z.coeff l
    by_cases hk : U.coeff k = 0
    · simp [hk]
    by_cases hl : Z.coeff l = 0
    · simp [hl]
    have hlt : cost p n t U i + cost p n t Z j < cost p n t U k + cost p n t Z l := by
      rcases lt_or_ge k i with hki|hki
      · exact Nat.add_lt_add_of_lt_of_le (hi₂ k hk hki) (hj₁ l hl)
      have : l < j := by
        by_contra! hle
        exact hne (Prod.ext (by simpa using (show k = i by omega)) (by simpa using
          (show l = j by omega)))
      exact Nat.add_lt_add_of_le_of_lt (hi₁ k hk) (hj₂ l hl this)
    rw [aux, aux, hkl] at hlt
    rw [padicValInt_dvd_iff, padicValInt.mul hk hl]
    exact Or.inr (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_add_lt_add_right hlt)))
  rw [Polynomial.coeff_mul, ← Finset.sum_erase_add d f hm] at hd
  have hu : (p : ℤ)^(e+1) ∣ U.coeff i * Z.coeff j := by
    simpa [f] using dvd_sub hd hsum
  rw [padicValInt_dvd_iff, padicValInt.mul hi hj] at hu
  exact Nat.not_succ_le_self e (hu.resolve_left (mul_ne_zero hi hj))

#print axioms product_charge


/-- The valuation at a rational direction in a unimodular chart when
the other multiplier has n vanishing Taylor coefficients. -/
theorem jet_charge {p n a : ℕ} [Fact p.Prime] {U Z S W : ℤ[X]} {τ : ℤ}
    (h : U * Z = C τ * S + X ^ n * W)
    (hprim : ∃ s ≤ a, ¬(p : ℤ) ∣ Z.coeff s)
    {r : ℕ} (hr : U.coeff r ≠ 0) :
    (n - (a+r)) * padicValInt p τ ≤ n * padicValInt p (U.coeff r) := by
  obtain ⟨s, hs, hp⟩ := hprim
  have hd (k : ℕ) (hk : k < n) : (p : ℤ) ^ padicValInt p τ ∣ (U * Z).coeff k := by
    rw [h, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_neg (not_le_of_gt hk), add_zero]
    exact dvd_mul_of_dvd_left (padicValInt_dvd τ) _
  have hg := product_charge hd hr (show Z.coeff s ≠ 0 from fun he => hp (he ▸ dvd_zero _))
  rw [padicValInt.eq_zero_of_not_dvd hp, add_zero] at hg
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  exact hg.trans (Nat.add_le_add_left (by rw [mul_comm _ (r+s), add_comm r s]
                                          exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hs _)) _)

#print axioms jet_charge

end ThreeCubesResearch.IX.JetPrime
