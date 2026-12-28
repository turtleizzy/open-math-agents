import Dec28PoleAlign

/-! At opposite endpoints of a noncube monomial, vanishing orders exclude low-degree sections. -/
namespace ThreeCubesResearch.Pole

open Polynomial PolynomialFlexNorm

private theorem drop {f : ℚ[X]} {k : ℕ} (hf : f ≠ 0) (bd : f.natDegree ≤ k)
    (top : f.coeff k=0) : f.natDegree < k := by
  refine lt_of_le_of_ne bd (fun e => ?_)
  rw [← e, coeff_natDegree] at top
  exact leadingCoeff_ne_zero.mpr hf top

theorem short_monomial {P Q R : ℚ[X]} {k r : ℕ} {t : ℚ}
    (id : P^3+Q^3+R^3=C t*X^r) (ht : t ≠ 0) (hr : ¬3 ∣ r)
    (constant : P.coeff 0≠0 ∨ Q.coeff 0≠0 ∨ R.coeff 0≠0)
    (dp : P.natDegree≤k) (dq : Q.natDegree≤k) (dr : R.natDegree≤k)
    {b : ℚ} (hb : b≠0) (pk : P.coeff k=b) (qk : Q.coeff k= -b)
    (rk : R.coeff k=0) : 3 < k := by
  by_contra! small
  obtain ⟨rz,opp,pn⟩ := aligned_monomial id ht hr constant dp dq dr hb pk qk rk
  let H := quad P Q
  have factor : (P+Q)*H+R^3=C t*X^r := by
    dsimp [H,quad]
    linear_combination id
  have dn : (C t*X^r).natDegree=r := by rw [natDegree_C_mul ht,natDegree_X_pow]
  have nz : P+Q≠0 := by
    intro z
    rw [z,zero_mul,zero_add] at factor
    rw [← factor,natDegree_pow] at dn
    omega
  have sz : (P+Q).coeff 0=0 := by rw [coeff_add,opp,add_neg_cancel]
  have sb : (P+Q).natDegree < k := by
    apply drop nz ((natDegree_add_le_of_le dp dq).trans (by simp))
    rw [coeff_add,pk,qk,add_neg_cancel]
  have sp : 0 < (P+Q).natDegree := by
    by_contra! h
    have q := drop nz h sz
    omega
  have rb : R.natDegree < k := by
    by_cases h : R=0
    · rw [h,natDegree_zero]
      omega
    exact drop h dr rk
  have htop : H.coeff (2*k)≠0 := by
    dsimp [H,quad]
    rw [coeff_add,coeff_sub,coeff_pow_of_natDegree_le dp,coeff_pow_of_natDegree_le dq,
      two_mul,coeff_mul_add_eq_of_natDegree_le dp dq,pk,qk]
    nlinarith [sq_pos_of_ne_zero hb]
  have hzero : ¬(X:ℚ[X]) ∣ H := by
    rw [X_dvd_iff]
    dsimp [H,quad]
    rw [coeff_zero_eq_eval_zero,eval_add,eval_sub,eval_pow,eval_pow,eval_mul,
      ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,opp]
    nlinarith [sq_pos_of_ne_zero pn]
  have hd := le_natDegree_of_ne_zero htop
  have hn : H ≠ 0 := by intro e; simp [e] at htop
  have d := natDegree_mul nz hn
  have bd : (R^3).natDegree < ((P+Q)*H).natDegree := by rw [natDegree_pow]; omega
  have eq := natDegree_add_eq_left_of_natDegree_lt bd
  rw [factor,dn] at eq
  have r3 : 3 ≤ r := by omega
  have dvd : (X:ℚ[X])^3 ∣ (P+Q)*H := by
    rw [eq_sub_of_add_eq factor]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow X r3) _) (pow_dvd_pow_of_dvd (X_dvd_iff.mpr rz) 3)
  have h := natDegree_le_of_dvd (prime_X.pow_dvd_of_dvd_mul_right 3 hzero dvd) nz
  rw [natDegree_X_pow] at h
  omega

end ThreeCubesResearch.Pole
