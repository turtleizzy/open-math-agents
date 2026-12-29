import Dec29ICNThueConn

/-! Clearing the denominator of a nonzero specialized linear form. -/
namespace ThreeCubesResearch.ICN.Thue
open Polynomial

private lemma degree_D_der {A : Poly} {k : ℕ} (h : A.natDegree ≤ k) :
    (D*derivative A).natDegree ≤ k+1 := by
  by_cases hn : derivative A=0
  · simp [hn]
  have hp := derivative_ne_zero.mp hn
  have ht : D.natDegree ≤ 2 := by
    unfold D
    apply le_trans (natDegree_sub_le _ _)
    rw [natDegree_ofNat]
    apply max_le (by decide)
    apply le_trans natDegree_mul_le
    rw [natDegree_ofNat,natDegree_pow,natDegree_X]
  apply le_trans natDegree_mul_le
  rw [natDegree_derivative]
  omega

private lemma deg_succ {A R T : Poly} {k : ℕ} {i : ℕ}
    (ha : A.natDegree ≤ k) (hr : R.natDegree ≤ k) (b c : ℕ)
    (eq : ((i:Poly)+1)*T=D*derivative A+((b:Poly)+54*(i:Poly))*X*A-(c:Poly)*R) :
    T.natDegree ≤ k+1 := by
  by_cases hz : T=0
  · simp [hz]
  have ne : (i:Poly)+1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (by omega)
  apply (natDegree_le_of_dvd (dvd_mul_left T ((i:Poly)+1)) (mul_ne_zero ne hz)).trans
  rw [eq]
  apply le_trans (natDegree_sub_le _ _)
  refine max_le ((natDegree_add_le _ _).trans (max_le (degree_D_der ha) ?_)) ?_
  · have h0 := natDegree_mul_le (p:=(54:Poly)) (q:=(i:Poly))
    rw [natDegree_ofNat,natDegree_natCast] at h0
    have h1 := natDegree_add_le (b:Poly) (54*(i:Poly))
    rw [natDegree_natCast] at h1
    have h2 := natDegree_mul_le (p:=(b:Poly)+54*(i:Poly)) (q:=X)
    rw [natDegree_X] at h2
    apply le_trans natDegree_mul_le
    omega
  · apply le_trans natDegree_mul_le
    rw [natDegree_natCast]
    omega

theorem Jet.degrees {P Q : ℕ → Poly} {k : ℕ} (h : Jet P Q)
    (hp : (P 0).natDegree ≤ k) (hq : (Q 0).natDegree ≤ k) (i : ℕ) :
    (P i).natDegree ≤ k+i ∧ (Q i).natDegree ≤ k+i := by
  induction i with
  | zero => exact ⟨hp,hq⟩
  | succ i ih =>
    exact ⟨deg_succ ih.1 ih.2 18 4 (i:=i) (by simpa only [Nat.cast_ofNat] using h.p i),
     deg_succ ih.2 ih.1 9 6 (i:=i) (by simpa only [Nat.cast_ofNat] using h.q i)⟩

theorem integer_specialization {P : Poly} {k : ℕ} {m : ℤ}
    (hm : m ≠ 0) (h : val P ∈ O) (hp : P.natDegree ≤ k) :
    ∃ a : ℤ, (a:ℚ)=(m:ℚ)^(3*k)*P.eval (4/(m:ℚ)^3) := by
  rw [val_def] at h
  choose f hf using coeff_O h
  have he : (scale P).eval ((m:ℚ)^3)⁻¹ = P.eval (4/(m:ℚ)^3) := by
    change (P.comp (4*X)).eval _ = _
    rw [eval_comp,eval_mul,eval_ofNat,eval_X,div_eq_mul_inv]
  have hd : (scale P).natDegree < k+1 := by
    change (P.comp (4*X)).natDegree < _
    rw [natDegree_comp]
    have ht : (4*X:Poly).natDegree ≤ 1 := by
      apply le_trans natDegree_mul_le
      rw [natDegree_ofNat,natDegree_X]
    exact Nat.lt_succ_of_le (by simpa using Nat.mul_le_mul hp ht)
  refine ⟨∑ i ∈ Finset.range (k+1), (m^3)^(k-i)*f i, ?_⟩
  rw [←he,eval_eq_sum_range' hd,Finset.mul_sum,Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hn : (m:ℚ)^3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
  have e := hf i
  rw [coeff_coe] at e
  rw [Int.cast_mul,Int.cast_pow,Int.cast_pow,e,pow_mul,inv_pow,← Nat.sub_add_cancel le,
    Nat.add_sub_cancel,pow_add]
  field_simp

theorem Jet.endpoint {P Q : ℕ → Poly} {k l J : ℕ} {m : ℤ}
    (h : Jet P Q) (hp : (P 0).natDegree ≤ k) (hq : (Q 0).natDegree ≤ k)
    (hp0 : val (P 0) ∈ O) (hq0 : val (Q 0) ∈ O) (hn : (Q 0).eval 0 ≠ 0)
    (he : X^(l+1) ∣ Err (P 0) (Q 0))
    (hj : 2*k+1 < l+J) (hm : m ≠ 0) (hd : D.eval (4/(m:ℚ)^3) ≠ 0) (r : ℚ) :
    ∃ i ≤ J, ∃ a b : ℤ,
      (a:ℚ)=(m:ℚ)^(3*(k+i))*(P i).eval (4/(m:ℚ)^3) ∧
      (b:ℚ)=(m:ℚ)^(3*(k+i))*(Q i).eval (4/(m:ℚ)^3) ∧
      (a:ℚ) ≠ r*(b:ℚ) := by
  have hz : (m:ℚ) ≠ 0 := by exact_mod_cast hm
  obtain ⟨i,hi,hne⟩ := h.nonvanishing hp hq hn he hj
    (div_ne_zero (by norm_num) (pow_ne_zero _ hz)) hd r
  obtain ⟨tp,tq⟩ := h.integral hp0 hq0 i
  obtain ⟨kp,kq⟩ := h.degrees hp hq i
  obtain ⟨a,ha⟩ := integer_specialization hm tp kp
  obtain ⟨b,hb⟩ := integer_specialization hm tq kq
  refine ⟨i,hi,a,b,ha,hb,?_⟩
  rw [ha,hb,mul_left_comm r]
  exact fun e => hne (mul_left_cancel₀ (pow_ne_zero _ hz) e)

#print axioms Jet.degrees
#print axioms integer_specialization
#print axioms Jet.endpoint
end ThreeCubesResearch.ICN.Thue
