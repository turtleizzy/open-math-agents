import Dec30IXAuxChoose

/-! An off-center coefficient gap excluded by an auxiliary prime. -/
namespace ThreeCubesResearch.IX.AuxGap

open Polynomial Finset

variable {R K : Type*} [CommRing R] [IsDomain R] [CharZero R] [Field K]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [IsDomain R] [CharZero R] in
private lemma coeff_block {H : R[X]} {n s k : ℕ}
    (hd : H.natDegree ≤ s) (hk : s ≤ k) :
    (H * (1+X)^n).coeff k =
      ∑ i ∈ range (s+1), H.coeff i * ↑(n.choose (k-i)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_add_X_pow]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro i _ hi
  have hi' : s < i := by simp at hi; omega
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi'), zero_mul]

omit [CharP K p] in
private lemma low_sum {H : R[X]} {n s k : ℕ} (φ : R →+* K)
    (hpn : p ≤ n) (hk : k < p) (hxi : n+s < p+k) (hd : H.natDegree ≤ s)
    (hz : (H * (1+X)^n).coeff k = 0) :
    ∑ i ∈ range (s+1), (H.map φ).coeff i * ↑(n.choose (k-i) / p) = 0 := by
  have hQ : ∑ i ∈ range (s+1), H.coeff i * (↑(n.choose (k-i) / p) : R) = 0 := by
    apply mul_left_cancel₀ (show (p:R) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [mul_zero, ← hz, coeff_block hd (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have hdv := (AuxChoose.middle (p:=p) (k:=k-i) hpn (by omega) (by omega) (by omega)).1
    rw [mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' hdv]
  simpa only [coeff_map, _root_.map_sum, _root_.map_mul, map_natCast, map_zero] using congrArg φ hQ

omit [IsDomain R] [CharZero R] in
private lemma high {F G : R[X]} {n r d : ℕ} (φ : R →+* K)
    (hpn : p ≤ n) (hs : n+r+d < 2*p)
    (hf : F.natDegree ≤ r) (hg : G.natDegree ≤ d)
    (hf₀ : (F.map φ).coeff 0 ≠ 0)
    (h : ∀ i ≤ d, (F * G * (1+X)^n).coeff (p+i) = 0) :
    G.map φ = 0 := by
  let Z := (F.map φ) * (1+X)^(n-p)
  have h0 : Z.coeff 0 ≠ 0 := by
    simpa [Z, coeff_zero_eq_eval_zero] using hf₀
  have hZ : ((G.map φ)*Z).natDegree < p := by
    have ha : Z.natDegree ≤ r + (n-p) := by
      unfold Z
      refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_map_le.trans hf) ?_)
      rw [natDegree_pow]
      have hd : (1+X : K[X]).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans ?_
        simp
      exact (Nat.mul_le_mul_left _ hd).trans (Nat.mul_one _).le
    exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_map_le.trans hg) ha)) (by omega)
  have he : (F * G * (1+X)^n).map φ = ((G.map φ)*Z) * (1+X^p) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X,
        show (1+X : K[X])^n = (1+X)^(n-p) * (1+X)^p from
          by rw [← pow_add, Nat.sub_add_cancel hpn],
        add_pow_char 1 X p, one_pow]
    unfold Z
    ring
  have hh (i : ℕ) (hi : i ≤ d) : ((G.map φ)*Z).coeff i = 0 := by
    have he' : ((F*G*(1+X)^n).map φ).coeff (p+i) = 0 := by
      rw [coeff_map, h i hi, _root_.map_zero]
    rw [he, mul_add, mul_one, coeff_add, coeff_eq_zero_of_natDegree_lt
      (hZ.trans_le (Nat.le_add_right p i)), zero_add, coeff_mul_X_pow',
      if_pos (by omega), Nat.add_sub_cancel_left] at he'
    exact he'
  have hall (i : ℕ) (hi : i ≤ d) : (G.map φ).coeff i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hu := hh i hi
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ] at hu
      have hw : ∑ j ∈ range i, (G.map φ).coeff j * Z.coeff (i-j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [ih _ (mem_range.mp hj) ((mem_range.mp hj).le.trans hi), zero_mul])
      change (∑ j ∈ range i, (G.map φ).coeff j * Z.coeff (i-j)) +
        (G.map φ).coeff i * Z.coeff (i-i) = 0 at hu
      rw [hw, zero_add, Nat.sub_self] at hu
      exact (mul_eq_zero.mp hu).resolve_right h0
  ext k
  rw [coeff_zero]
  rcases le_or_gt k d with hk|hk
  · exact hall k hk
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_map_le.trans hg).trans_lt hk)


/-- A little over 2d steps around p cannot all be absent. Over the
residue field F must have either nonzero constant coefficient or a single
monomial at degree r. G need only be primitive of degree at most d. -/
theorem auxiliary_gap {F G : R[X]} {n r d : ℕ} (φ : R →+* K)
    (hpn : p ≤ n) (hs : n+r+2*d+1 < 2*p)
    (hf : F.natDegree ≤ r) (hg : G.natDegree ≤ d)
    (hf₀ : (F.map φ).coeff 0 ≠ 0 ∨
      ∃ c : K, c ≠ 0 ∧ F.map φ = C c * X^r)
    (hg₀ : G.map φ ≠ 0) :
    ∃ k : ℕ, p ≤ k+d+1 ∧ k ≤ p+d ∧ (F * G * (1+X)^n).coeff k ≠ 0 := by
  by_contra! hz
  rcases hf₀ with h0|⟨c,hc,h0⟩
  · exact hg₀ (high φ hpn (by omega) hf hg h0 (fun i hi => hz _ (by omega) (by omega)))
  let x : Fin (d+1) → ℕ := fun j => p-1-d-r+j.val
  have hx : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    exact Nat.add_left_cancel hij
  have hx' (j : Fin (d+1)) : x j < p := by unfold x; omega
  have hxi (j : Fin (d+1)) : n+d < p+x j := by unfold x; omega
  have h (j : Fin (d+1)) :
      ∑ i ∈ range (d+1), (G.map φ).coeff i * ↑(n.choose (x j-i)/p) = 0 := by
    have hxj : x j+r < p := by unfold x; omega
    have hxj' : p ≤ x j+r+d+1 := by unfold x; omega
    have hu := low_sum φ hpn hxj
      (show n+(r+d) < p+(x j+r) by have := hxi j; omega)
      (natDegree_mul_le.trans (Nat.add_le_add hf hg)) (hz _ hxj' (by omega))
    rw [Polynomial.map_mul, h0, mul_assoc, Nat.add_assoc, Finset.sum_range_add] at hu
    simp only [coeff_C_mul, coeff_X_pow_mul'] at hu
    have hw : ∑ i ∈ range r, c * (if r ≤ i then (G.map φ).coeff (i-r) else 0) *
        ↑(n.choose (x j+r-i) / p) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [if_neg (not_le_of_gt (mem_range.mp hi)), mul_zero, zero_mul]
    rw [hw, zero_add] at hu
    apply mul_left_cancel₀ hc
    rw [mul_zero, ← hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (Nat.le_add_right r i), Nat.add_sub_cancel_left,
        show x j+r-(r+i) = x j-i by omega, mul_assoc]
  have hall := AuxChoose.unsigned_rows hpn (by omega) x _ hx hx' hxi h
  apply hg₀
  ext k
  rw [coeff_zero]
  rcases le_or_gt k d with hk|hk
  · exact hall k hk
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_map_le.trans hg).trans_lt hk)

#print axioms auxiliary_gap

end ThreeCubesResearch.IX.AuxGap
