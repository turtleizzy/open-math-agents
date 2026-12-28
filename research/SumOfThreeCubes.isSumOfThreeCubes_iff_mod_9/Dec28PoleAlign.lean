import Dec28PoleMonomial
import LowDegreePolynomialObstruction

/-! The two endpoint quadratic norms have a common monomial scale. -/
namespace ThreeCubesResearch.Pole

open Polynomial PolynomialFlexNorm

private theorem coefficient {P Q : ℚ[X]} {k : ℕ} (hp : P.natDegree≤k) (hq : Q.natDegree≤k) :
    (quad P Q).coeff (2*k)=quad (P.coeff k) (Q.coeff k) := by
  unfold quad
  rw [coeff_add,coeff_sub, coeff_pow_of_natDegree_le hp,coeff_pow_of_natDegree_le hq,
    two_mul, coeff_mul_add_eq_of_natDegree_le hp hq]

private theorem pair_endpoint {P Q R : ℚ[X]} {k r : ℕ} {t : ℚ} (id : P^3+Q^3+R^3=C t*X^r)
    (hp : P.natDegree≤k) (hq : Q.natDegree≤k) (nz : quad (P.coeff k) (Q.coeff k)≠0) :
    ∃u : ℚ, u^3=t^(2*k)*(quad (P.coeff 0) (Q.coeff 0)/quad (P.coeff k) (Q.coeff k))^r := by
  have co := coefficient hp hq
  have cn : (quad P Q).coeff (2*k)≠0 := co.trans_ne nz
  have bound : (quad P Q).natDegree≤2*k := by
    have l₁ : (P^2).natDegree≤2*k := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp)
    have l₂ : (P*Q).natDegree≤2*k := natDegree_mul_le.trans (by omega)
    have l₃ : (Q^2).natDegree≤2*k := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq)
    exact (natDegree_add_le_of_le (natDegree_sub_le_of_le l₁ l₂) l₃).trans (by simp)
  have deg := natDegree_eq_of_le_of_coeff_ne_zero bound cn
  have hz : quad P Q≠0 := by intro h; simp [h] at cn
  obtain ⟨u,h⟩ := norm_monomial (V:=R) (a:=t) (r:=r) hz deg (by
    refine ⟨P+Q,?_⟩
    unfold quad
    linear_combination -id)
  refine ⟨u,?_⟩
  rwa [leadingCoeff,deg,co,coeff_zero_eq_eval_zero,
    show eval (0:ℚ) (quad P Q)=quad (P.coeff 0) (Q.coeff 0) by simp [quad,coeff_zero_eq_eval_zero]] at h

/-- Two different nonzero flex directions would force a power of nine with exponent prime to three to be a cube. -/
private theorem different {P Q R : ℚ[X]} {k r : ℕ} {t : ℚ} (id : P^3+Q^3+R^3=C t*X^r)
    (ht : t≠0) (hr : ¬3 ∣ r)
    (dp : P.natDegree≤k) (dq : Q.natDegree≤k) (dr : R.natDegree≤k)
    {a b : ℚ} (ha : a≠0) (hb : b≠0)
    (p₀ : P.coeff 0=a) (q₀ : Q.coeff 0=0) (r₀ : R.coeff 0= -a)
    (pₖ : P.coeff k=b) (qₖ : Q.coeff k= -b) (rₖ : R.coeff k=0) : False := by
  have pos := sq_pos_of_ne_zero hb
  obtain ⟨u,hu⟩ := pair_endpoint id dp dq (by rw [pₖ,qₖ]; unfold quad; nlinarith)
  have other : P^3+R^3+Q^3=C t*X^r := by linear_combination id
  obtain ⟨v,hv⟩ := pair_endpoint other dp dr (by rw [pₖ,rₖ];simp [quad,hb])
  simp only [p₀,q₀,r₀,pₖ,qₖ,rₖ,quad] at hu hv
  have hu' : u^3=t^(2*k)*(a^2/(3*b^2))^r := by
    rw [hu]
    congr 2
    ring_nf
  have hv' : v^3=t^(2*k)*(3*a^2/b^2)^r := by
    rw [hv]
    congr 2
    ring_nf
  have un : u≠0 := by
    intro h
    rw [h, zero_pow (show 3 ≠ 0 by decide)] at hu'
    exact (show t^(2*k)*(a^2/(3*b^2))^r ≠ 0 by positivity) hu'.symm
  apply nine_obstruction (u:=v/u) hr
  rw [div_pow,div_eq_iff (pow_ne_zero 3 un),hv',hu']
  calc
    _= t^(2*k)*(9*(a^2/(3*b^2)))^r := by
      have eq : 3*a^2/b^2=9*(a^2/(3*b^2)) := by field_simp; ring
      rw [eq]
    _=_ := by rw [mul_pow];ring

private theorem opposite {a b : ℚ} (h : a^3+b^3=0) : b= -a := by
  apply (Odd.pow_inj (by decide : Odd 3)).mp
  linear_combination h

theorem aligned_monomial {P Q R : ℚ[X]} {k r : ℕ} {t : ℚ} (id : P^3+Q^3+R^3=C t*X^r)
    (ht : t ≠ 0) (hr : ¬3 ∣ r) (constant : P.coeff 0≠0 ∨ Q.coeff 0≠0 ∨ R.coeff 0≠0)
    (dp : P.natDegree≤k) (dq : Q.natDegree≤k) (dr : R.natDegree≤k)
    {b : ℚ} (hb : b≠0) (pk : P.coeff k=b) (qk : Q.coeff k= -b) (rk : R.coeff k=0) :
    R.coeff 0=0 ∧ Q.coeff 0= -(P.coeff 0) ∧ P.coeff 0≠0 := by
  have hr' : r ≠ 0 := by omega
  have c₀ := congrArg (eval (0:ℚ)) id
  simp only [eval_add,eval_pow,eval_X,eval_C,eval_mul,zero_pow hr',mul_zero,←coeff_zero_eq_eval_zero] at c₀
  have pairs := LowDegreePolynomialObstruction.rat_cube_sum_zero c₀
  have rz : R.coeff 0=0 := by
    by_contra rn
    rcases pairs with pn|qn|rn'
    · have eq := opposite (a:=Q.coeff 0) (b:=R.coeff 0) (by simpa [pn] using c₀)
      have nz : Q.coeff 0≠0 := fun qz => rn (by simpa [qz] using eq)
      have swap : Q^3+P^3+R^3=C t*X^r := by linear_combination id
      exact different swap ht hr dq dp dr nz (neg_ne_zero.mpr hb) rfl pn eq qk (by simpa using pk) rk
    · have eq := opposite (a:=P.coeff 0) (b:=R.coeff 0) (by simpa [qn] using c₀)
      have nz : P.coeff 0≠0 := fun pz => rn (by simpa [pz] using eq)
      exact different id ht hr dp dq dr nz hb rfl qn eq pk qk rk
    · exact rn rn'
  have opp := opposite (a:=P.coeff 0) (b:=Q.coeff 0) (by simpa [rz] using c₀)
  have pn : P.coeff 0≠0 := by
    intro z
    simp [z,rz,opp] at constant
  exact ⟨rz,opp,pn⟩

end ThreeCubesResearch.Pole
