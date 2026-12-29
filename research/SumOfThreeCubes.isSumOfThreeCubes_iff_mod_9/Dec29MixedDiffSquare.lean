import Dec29MixedDiffOrder
import Dec29FiniteDiffLeading

/-! The exact order of the derivatives of a polynomial square-root approximation. -/
namespace ThreeCubesResearch.MixedDiff

open Polynomial XS.Tri FiniteDiff

def extra (d : ℕ) := padicValNat 3 (oddFactors d).natAbs

lemma odd_ne (d : ℕ) : oddFactors d ≠ 0 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [oddFactors]
    exact mul_ne_zero (by omega) ih

lemma odd_dvd {i d : ℕ} (h : d ≤ i) : oddFactors d ∣ oddFactors i := by
  induction i,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ i hi ih => rw [oddFactors];exact dvd_mul_of_dvd_right ih _

lemma exact_int {x : ℤ} (hx : x ≠ 0) : Exact (padicValNat 3 x.natAbs) x := by
  have hg := exact_nat (Int.natAbs_ne_zero.mpr hx)
  rw [Int.natCast_natAbs] at hg
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h] at hg
  rw [abs_of_nonpos h] at hg
  exact exact_of (by simpa using hg.dvd) (by simpa using hg.not_dvd)

theorem sqrt_jets {k d : ℕ} {P R : ℤ[X]} {b : ℤ} (hu : ¬3∣P.coeff 0)
    (sq : P^2-C (b^2)*(1-X)=X^(k+1)*R) (ht : P.natDegree ≤ k) (hd : d ≤ k) :
    Jets P d (extra d) := by
  have hunit (i : ℕ) : ¬(3:ℤ)∣(-2:ℤ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih => rw [pow_succ]; exact unit_mul ih (by decide)
  have formula (i : ℕ) (hi : i≤k) : (-2)^i*jet P i = P.coeff 0 * oddFactors i := by
    induction i with
    | zero => simp [jet_eq,oddFactors]
    | succ i ih =>
      have h := sqrt_coeff hu sq i hi
      specialize ih (by omega)
      rw [jet_eq] at ih
      rw [jet_eq,pow_succ,Nat.factorial_succ,oddFactors]
      push_cast
      linear_combination (1-2*(i:ℤ))*ih-(-2:ℤ)^i*(i.factorial:ℤ)*h
  have he : Exact (extra d) (oddFactors d) := exact_int (odd_ne _)
  have all (i : ℕ) (hi : d ≤ i) : (3:ℤ)^(extra d) ∣ jet P i := by
    by_cases hp : i ≤ k
    · apply cancel_pow (hunit i)
      rw [formula i hp]
      exact dvd_mul_of_dvd_right (he.dvd.trans (odd_dvd hi)) _
    rw [jet_eq,coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
    exact dvd_zero _
  refine ⟨exact_of (all d le_rfl) ?_,all⟩
  intro h
  have g := dvd_mul_of_dvd_right h ((-2:ℤ)^d)
  rw [formula d hd] at g
  exact he.not_dvd (cancel_pow hu g)

theorem approximant (k d : ℕ) (hk : 0 < k) (hd : d ≤ k) :
    ∃ (P R : ℤ[X]) (b : ℤ), P.coeff 0=b ∧ ¬3∣b ∧
      P^2-C (b^2)*(1-X)=X^(k+1)*R ∧ Jets P d (extra d) := by
  obtain ⟨t⟩ := taylor k hk
  obtain ⟨V,hV⟩ := t.vpos.polynomial
  obtain ⟨R,hR⟩ := t.rpos.polynomial
  let P := Polynomial.C t.B-X*V
  have e (a : ℤ) : P.eval a = t.P a := by
    simp [P,hV]
    linear_combination t.val a
  have eq : P^2-C (t.B^2)*(1-X)=X^(k+1)*R := by
    apply Polynomial.funext
    intro a
    simp [e,hR,t.res]
  have hp : P.coeff 0 = t.B := by simp [P]
  refine ⟨P,R,t.B,hp,t.unit,eq,sqrt_jets (by rw [hp];exact t.unit) eq ?_ hd⟩
  apply (degree_of_constant (P:=P) (k:=k) (c:=t.C) ?_).1
  intro i
  simpa only [e,one_mul,one_pow,mul_one] using t.top 1 i

#print axioms approximant

end ThreeCubesResearch.MixedDiff
