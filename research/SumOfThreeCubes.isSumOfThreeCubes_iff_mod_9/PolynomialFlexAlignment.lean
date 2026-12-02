import PolynomialFlexNorm
import LowDegreePolynomialObstruction

/-! The specialization at zero and the leading coefficients of an arbitrary
polynomial section of the linear target give the same Fermat flex. The
nonzero scalar relating the two triples must itself be a rational cube. -/
noncomputable section
namespace ThreeCubesResearch.PolynomialFlexAlignment

open Polynomial PolynomialFlexNorm

private theorem coefficient {P Q : ℚ[X]} {k : ℕ} (hp : P.natDegree≤k) (hq : Q.natDegree≤k) :
    (quad P Q).coeff (2*k)=quad (P.coeff k) (Q.coeff k) := by
  unfold quad
  rw [coeff_add,coeff_sub, coeff_pow_of_natDegree_le hp,coeff_pow_of_natDegree_le hq,
    two_mul, coeff_mul_add_eq_of_natDegree_le hp hq]

private theorem pair_endpoint {P Q R : ℚ[X]} {k : ℕ} (id : P^3+Q^3+R^3=X)
    (hp : P.natDegree≤k) (hq : Q.natDegree≤k) (nz : quad (P.coeff k) (Q.coeff k)≠0) :
    ∃u : ℚ, u^3=quad (P.coeff 0) (Q.coeff 0)/quad (P.coeff k) (Q.coeff k) := by
  have co := coefficient hp hq
  have cn : (quad P Q).coeff (2*k)≠0 := co.trans_ne nz
  have bound : (quad P Q).natDegree≤2*k := by
    have l₁ : (P^2).natDegree≤2*k := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp)
    have l₂ : (P*Q).natDegree≤2*k := natDegree_mul_le.trans (by omega)
    have l₃ : (Q^2).natDegree≤2*k := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq)
    exact (natDegree_add_le_of_le (natDegree_sub_le_of_le l₁ l₂) l₃).trans (by simp)
  have deg := natDegree_eq_of_le_of_coeff_ne_zero bound cn
  have hz : quad P Q≠0 := by intro h; simp [h] at cn
  obtain ⟨u,h⟩ := pair_ratio id hz
  refine ⟨u,?_⟩
  rwa [leadingCoeff,deg,co,coeff_zero_eq_eval_zero,
    show eval (0:ℚ) (quad P Q)=quad (P.coeff 0) (Q.coeff 0) by simp [quad,coeff_zero_eq_eval_zero]] at h

/-- Two different nonzero flex directions would force nine to be a cube. -/
private theorem different {P Q R : ℚ[X]} {k : ℕ} (id : P^3+Q^3+R^3=X)
    (dp : P.natDegree≤k) (dq : Q.natDegree≤k) (dr : R.natDegree≤k)
    {a b : ℚ} (ha : a≠0) (hb : b≠0)
    (p₀ : P.coeff 0=a) (q₀ : Q.coeff 0=0) (r₀ : R.coeff 0= -a)
    (pₖ : P.coeff k=b) (qₖ : Q.coeff k= -b) (rₖ : R.coeff k=0) : False := by
  have pos := sq_pos_of_ne_zero hb
  obtain ⟨u,hu⟩ := pair_endpoint id dp dq (by rw [pₖ,qₖ]; unfold quad; nlinarith)
  have other : P^3+R^3+Q^3=X := by linear_combination id
  obtain ⟨v,hv⟩ := pair_endpoint other dp dr (by rw [pₖ,rₖ];simp [quad,hb])
  simp only [p₀,q₀,r₀,pₖ,qₖ,rₖ,quad] at hu hv
  have one : u^3*(3*b^2)=a^2 := by
    convert (eq_div_iff (by nlinarith : b^2-b*(-b)+(-b)^2≠0)).mp hu using 1 <;> ring
  have two : v^3*b^2=3*a^2 := by
    convert (eq_div_iff (by nlinarith : b^2-b*0+0^2≠0)).mp hv using 1 <;> ring
  have un : u≠0 := by
    rintro rfl
    norm_num at one
    exact (sq_pos_of_ne_zero ha).ne' one.symm
  apply nine_not_cube (v/u)
  rw [div_pow,div_eq_iff (pow_ne_zero 3 un)]
  apply mul_right_cancel₀ (sq_pos_of_ne_zero hb).ne'
  linear_combination two-3*one

private theorem opposite {a b : ℚ} (h : a^3+b^3=0) : b= -a := by
  apply (Odd.pow_inj (by decide : Odd 3)).mp
  linear_combination h

private theorem not_all_zero {P Q R : ℚ[X]} (id : P^3+Q^3+R^3=X)
    (p : P.coeff 0=0) (q : Q.coeff 0=0) (r : R.coeff 0=0) : False := by
  have div {S : ℚ[X]} (hs : S.coeff 0=0) : X∣S := X_dvd_iff.mpr hs
  obtain ⟨p₁,hp⟩ := div p
  obtain ⟨q₁,hq⟩ := div q
  obtain ⟨r₁,hr⟩ := div r
  have dv : (X:ℚ[X])^3∣X := by
    refine ⟨p₁^3+q₁^3+r₁^3,?_⟩
    calc
      X=P^3+Q^3+R^3 := id.symm
      _=X^3*(p₁^3+q₁^3+r₁^3) := by rw [hp,hq,hr];ring
  have deg := natDegree_le_of_dvd dv X_ne_zero
  norm_num at deg

/-- Normalize the two leading coefficients to b,-b. This theorem identifies
all constants at zero, including the cube class of b, with no upper degree
restriction. -/
theorem aligned {P Q R : ℚ[X]} {k : ℕ} (id : P^3+Q^3+R^3=X)
    (dp : P.natDegree≤k) (dq : Q.natDegree≤k) (dr : R.natDegree≤k)
    {b : ℚ} (hb : b≠0) (pk : P.coeff k=b) (qk : Q.coeff k= -b) (rk : R.coeff k=0) :
    R.coeff 0=0 ∧ Q.coeff 0= -(P.coeff 0) ∧ P.coeff 0≠0 ∧ ∃u : ℚ, P.coeff 0=u^3*b := by
  have c₀ := congrArg (eval (0:ℚ)) id
  simp only [eval_add,eval_pow,eval_X,←coeff_zero_eq_eval_zero] at c₀
  have pairs := LowDegreePolynomialObstruction.rat_cube_sum_zero c₀
  have rz : R.coeff 0=0 := by
    by_contra rn
    rcases pairs with pn|qn|rn'
    · have eq := opposite (a:=Q.coeff 0) (b:=R.coeff 0) (by simpa [pn] using c₀)
      have nz : Q.coeff 0≠0 := fun qz => rn (by simpa [qz] using eq)
      have swap : Q^3+P^3+R^3=X := by linear_combination id
      exact different swap dq dp dr nz (neg_ne_zero.mpr hb) rfl pn eq qk (by simpa using pk) rk
    · have eq := opposite (a:=P.coeff 0) (b:=R.coeff 0) (by simpa [qn] using c₀)
      have nz : P.coeff 0≠0 := fun pz => rn (by simpa [pz] using eq)
      exact different id dp dq dr nz hb rfl qn eq pk qk rk
    · exact rn rn'
  have opp := opposite (a:=P.coeff 0) (b:=Q.coeff 0) (by simpa [rz] using c₀)
  have pn : P.coeff 0≠0 := fun pz => not_all_zero id pz (by simpa [pz] using opp) rz
  have sumdiv : P+R∣X-Q^3 := by
    refine ⟨quad P R,?_⟩
    unfold quad
    linear_combination -id
  have top : (P+R).coeff k=b := by simp [coeff_add,pk,rk]
  have sn : P+R≠0 := by intro h; simp [h,hb.symm] at top
  have deg : (P+R).natDegree=k := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_add_le_of_le dp dr).trans (by simp)) (top.trans_ne hb)
  obtain ⟨u,hu⟩ := cube_ratio sn sumdiv
  rw [leadingCoeff,deg,top,coeff_add,rz,add_zero] at hu
  exact ⟨rz,opp,pn,u,((eq_div_iff hb).mp hu).symm⟩

private theorem oriented {P Q R : ℚ[X]} {k : ℕ} (id : P^3+Q^3+R^3=X)
    (dp : P.natDegree≤k) (dq : Q.natDegree≤k) (dr : R.natDegree≤k)
    (non : P.coeff k≠0 ∨ Q.coeff k≠0)
    (sum : (P.coeff k)^3+(Q.coeff k)^3=0) (rk : R.coeff k=0) :
    ∃ u : ℚ, u≠0 ∧ P.coeff 0=u^3*P.coeff k ∧ Q.coeff 0=u^3*Q.coeff k ∧
      R.coeff 0=u^3*R.coeff k := by
  have qk := opposite sum
  have pb : P.coeff k≠0 := by
    intro z
    obtain hn|hn := non
    · exact hn z
    · exact hn (by simpa [z] using qk)
  obtain ⟨rz,opp,pn,u,eq⟩ := aligned id dp dq dr pb rfl qk rk
  have un : u≠0 := by intro h;exact pn (by simpa [h] using eq)
  exact ⟨u,un,eq,by rw [opp,qk,eq];ring,by rw [rz,rk,mul_zero]⟩

/-- In any degree, the whole constant vector is a nonzero rational cube times
the leading vector, taken at the common maximal degree. -/
theorem end_scalars {P Q R : ℚ[X]} {k : ℕ} (id : P^3+Q^3+R^3=X) (kp : 0<k)
    (dp : P.natDegree≤k) (dq : Q.natDegree≤k) (dr : R.natDegree≤k)
    (non : P.coeff k≠0 ∨ Q.coeff k≠0 ∨ R.coeff k≠0) :
    ∃ u : ℚ, u≠0 ∧ P.coeff 0=u^3*P.coeff k ∧ Q.coeff 0=u^3*Q.coeff k ∧
      R.coeff 0=u^3*R.coeff k := by
  have top := congrArg (fun f : ℚ[X] => f.coeff (3*k)) id
  have small : (X:ℚ[X]).coeff (3*k)=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X];omega)
  simp only [coeff_add,coeff_pow_of_natDegree_le dp,coeff_pow_of_natDegree_le dq,
    coeff_pow_of_natDegree_le dr,small] at top
  rcases LowDegreePolynomialObstruction.rat_cube_sum_zero top with p|q|r
  · obtain ⟨u,un,eq,er,ep⟩ := oriented (P:=Q) (Q:=R) (R:=P) (by linear_combination id) dq dr dp
      (by simpa [p] using non) (by simpa [p] using top) p
    exact ⟨u,un,ep,eq,er⟩
  · have non' : P.coeff k≠0 ∨ R.coeff k≠0 := by simpa [q] using non
    obtain ⟨u,un,ep,er,eq⟩ := oriented (P:=P) (Q:=R) (R:=Q) (by linear_combination id) dp dr dq
      non' (by simpa [q] using top) q
    exact ⟨u,un,ep,eq,er⟩
  · exact oriented id dp dq dr (by simpa [r] using non) (by simpa [r] using top) r

#print axioms end_scalars
#print axioms aligned
end ThreeCubesResearch.PolynomialFlexAlignment
