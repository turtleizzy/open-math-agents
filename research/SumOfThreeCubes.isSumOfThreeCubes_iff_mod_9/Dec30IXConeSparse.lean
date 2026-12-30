import Mathlib

/-! A coefficient gap at a multiple nonzero root in characteristic zero. -/
namespace ThreeCubesResearch.IX.Cone

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

theorem euler_coeff (p : K[X]) (j i : ℕ) :
    (X*derivative p-C (j : K)*p).coeff i = ((i : K) - (j : K))*p.coeff i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, Nat.cast_succ]
    ring

omit [CharZero K] in
theorem euler_dvd {p : K[X]} {a : K} {m : ℕ}
    (h : (X-C a)^(m+1) ∣ p) (j : ℕ) :
    (X-C a)^m ∣ X*derivative p-C (j : K)*p := by
  obtain ⟨q,rfl⟩ := h
  refine ⟨X*(C ((m:K)+1)*q+(X-C a)*derivative q)-C (j:K)*(X-C a)*q, ?_⟩
  rw [derivative_mul, derivative_pow, derivative_X_sub_C, Nat.cast_succ,
    Nat.add_sub_cancel, pow_succ]
  ring

/-- Applying X d/dX minus one of the active indices kills exactly that term. -/
theorem root_lt_terms {p : K[X]} {a : K} {m : ℕ}
    (ha : a ≠ 0) (hp : p ≠ 0) (h : (X-C a)^m ∣ p) :
    m < p.support.card := by
  induction m generalizing p with
  | zero => exact Finset.card_pos.mpr (support_nonempty.mpr hp)
  | succ m ih =>
    obtain ⟨j,hj⟩ := support_nonempty.mpr hp
    let q := X*derivative p-C (j : K)*p
    have hs : q.support = p.support.erase j := by
      ext i
      simp only [q, Finset.mem_erase, mem_support_iff, euler_coeff, ne_eq,
                 mul_eq_zero, sub_eq_zero, Nat.cast_inj, not_or]
    have hn : q ≠ 0 := by
      intro he
      have hu : p.support = {j} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hj, ?_⟩
        intro i hi
        by_contra hn
        have hm := Finset.mem_erase.mpr ⟨hn,hi⟩
        rw [← hs,he] at hm
        simp at hm
      have hr := IsRoot.def.mp (dvd_iff_isRoot.mp
        (dvd_trans (dvd_pow_self (X-C a) (Nat.succ_ne_zero m)) h))
      have hjn := mem_support_iff.mp hj
      have hx := p.as_sum_support_C_mul_X_pow
      rw [hu, Finset.sum_singleton] at hx
      apply (mul_ne_zero hjn (pow_ne_zero j ha))
      simpa [eval_mul] using (show eval a (C (p.coeff j)*X^j) = 0 from
        (congrArg (eval a) hx).symm.trans hr)
    have ht := ih hn (euler_dvd h j)
    rw [hs,Finset.card_erase_of_mem hj] at ht
    omega

/-- Inside the degree interval a missing block can have length at most
the degree minus the multiplicity. -/
theorem support_gap {p : K[X]} {a : K} {m i j : ℕ}
    (ha : a ≠ 0) (hp : p ≠ 0) (h : (X-C a)^m ∣ p)
    (hj : j ≤ p.natDegree)
    (hz : ∀ k, i ≤ k → k ≤ j → p.coeff k = 0) :
    m + (j+1-i) ≤ p.natDegree := by
  have hs : Disjoint p.support (Finset.Icc i j) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hl
    have h' := Finset.mem_Icc.mp hl
    exact (mem_support_iff.mp hk) (hz k h'.1 h'.2)
  have hu : p.support ∪ Finset.Icc i j ⊆ Finset.range (p.natDegree+1) := by
    intro k hk
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hk with ho | ho
    · exact Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp ho))
    · exact Nat.lt_succ_of_le ((Finset.mem_Icc.mp ho).2.trans hj)
  have hc := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hs, Nat.card_Icc, Finset.card_range] at hc
  have ht := root_lt_terms ha hp h
  omega


/-- A forbidden interval for the weighted indices. Use the top index
of the polynomial if the right endpoint would pass it. -/
theorem weighted_gap {p : K[X]} {a : K} {m r : ℕ} {w L U : ℝ}
    (ha : a ≠ 0) (hp : p ≠ 0) (h : (X-C a)^m ∣ p)
    (hd : p.natDegree = m+r) (hw : 0 < w)
    (hL : L < (p.natDegree : ℝ)*w) (hU : (r : ℝ)*w ≤ U)
    (hz : ∀ i : ℕ, L < i*w → i*w ≤ U → p.coeff i = 0) :
    U-L < ((r:ℝ)+1)*w := by
  by_contra! hh
  have hut : U < (p.natDegree : ℝ)*w := by
    by_contra! he
    exact (mem_support_iff.mp (natDegree_mem_support_of_nonzero hp))
      (hz _ hL he)
  let j := ⌊U/w⌋₊
  have hr : r ≤ j := Nat.le_floor ((le_div_iff₀ hw).mpr hU)
  have hu : 0 ≤ U/w := div_nonneg
    ((mul_nonneg (Nat.cast_nonneg _) hw.le).trans hU) hw.le
  have hl : (j:ℝ)*w ≤ U := (le_div_iff₀ hw).mp (Nat.floor_le hu)
  have hh' : U < ((j:ℝ)+1)*w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  have hj : j ≤ p.natDegree := by
    have hlt := (mul_lt_mul_iff_left₀ hw).mp (hl.trans_lt hut)
    exact_mod_cast hlt.le
  have hgap := support_gap (i := j-r) ha hp h hj (by
    intro k hk hk'
    apply hz
    · have hk'' : (j:ℝ)-(r:ℝ) ≤ k := by
        rw [← Nat.cast_sub hr]
        exact_mod_cast hk
      have h0 := mul_le_mul_of_nonneg_right hk'' hw.le
      linarith
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hw.le).trans hl)
  omega

#print axioms weighted_gap
#print axioms euler_coeff
#print axioms euler_dvd
#print axioms root_lt_terms
#print axioms support_gap

end ThreeCubesResearch.IX.Cone
