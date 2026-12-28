import Dec28XSTriSharp

/-! Reading the top coefficient of the integral Taylor approximation
from its prescribed forward difference. -/
namespace ThreeCubesResearch.XS.Tri

open Polynomial Differences

theorem Positive.polynomial {f : ℤ → ℤ} (p : Positive f) :
    ∃ P : ℤ[X], ∀ x : ℤ, P.eval x=f x := by
  induction p with
  | constant a _ => exact ⟨C a,fun _ => eval_C⟩
  | variableX => exact ⟨X,fun _ => eval_X⟩
  | add _ _ i j =>
    obtain ⟨P,a⟩ := i
    obtain ⟨Q,b⟩ := j
    exact ⟨P+Q,fun x => by rw [eval_add,a,b]⟩
  | mul _ _ i j =>
    obtain ⟨P,a⟩ := i
    obtain ⟨Q,b⟩ := j
    exact ⟨P*Q,fun x => by rw [eval_mul,a,b]⟩

theorem top_difference (k : ℕ) (P : ℤ[X]) (h : P.natDegree≤k) (i : ℕ) :
    D k (fun j => P.eval (j:ℤ)) i=(k.factorial:ℤ)*P.coeff k := by
  induction k generalizing i P with
  | zero =>
    have e (j : ℤ) : P.eval j=P.coeff 0 := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero (by omega : P.natDegree=0)]
      rw [eval_C]
    simp [D,e]
  | succ k ih =>
    have pd : P.divX.natDegree≤k := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    let g := fun j : ℕ => P.divX.eval (j:ℤ)
    have e : diff (fun j : ℕ => P.eval (j:ℤ))=diff (fun j => j*g j) := by
      have v (x : ℤ) : P.eval x=x*P.divX.eval x+P.coeff 0 := by
        conv_lhs => rw [←P.divX_mul_X_add,eval_add,eval_mul,eval_X,eval_C]
        ring
      funext j
      dsimp only [diff,g]
      rw [v,v]
      ring
    rw [D,e,←D,Dlinear k g,D_succ k g]
    unfold g
    rw [ih _ pd,ih _ pd,coeff_divX,Nat.factorial_succ]
    push_cast
    ring

theorem degree_of_constant {k : ℕ} {P : ℤ[X]} {c : ℤ}
    (h : ∀ i : ℕ, D k (fun j => P.eval (j:ℤ)) i=c) :
    P.natDegree≤k ∧ c=(k.factorial:ℤ)*P.coeff k := by
  have l : P.natDegree≤k := by
    by_contra! e
    have w (j : ℕ) (hj : k+1≤j) (i : ℕ) :
        D j (fun a => P.eval (a:ℤ)) i=0 := by
      induction j,hj using Nat.le_induction generalizing i with
      | base => rw [D_succ,h,h,sub_self]
      | succ j hj ih => rw [D_succ,ih,ih,sub_self]
    have nz : P≠0 := by intro z; simp [z] at e
    have t := w P.natDegree e 0
    rw [top_difference _ P le_rfl,coeff_natDegree] at t
    exact (mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr nz)) t
  exact ⟨l,(h 0).symm.trans (top_difference _ _ l _)⟩

theorem Taylor.polynomial {k : ℕ} (t : Taylor k) :
    ∃ P R : ℤ[X], P.coeff 0=t.B ∧ P^2-Polynomial.C (t.B^2)*(1-X)=X^(k+1)*R ∧
      t.C=(k.factorial:ℤ)*P.coeff k := by
  obtain ⟨V,hV⟩ := t.vpos.polynomial
  obtain ⟨R,hR⟩ := t.rpos.polynomial
  let P := Polynomial.C t.B-X*V
  have value (x : ℤ) : P.eval x=t.P x := by
    simp [P,hV]
    linear_combination t.val x
  refine ⟨P,R,by simp [P],?_,?_⟩
  · apply Polynomial.funext
    intro x
    simp [value,hR,t.res]
  · apply (degree_of_constant (P:=P) (k:=k) (c:=t.C) ?_).2
    intro i
    simpa only [value,one_mul,one_pow,mul_one] using t.top 1 i

#print axioms top_difference
#print axioms Taylor.polynomial
end ThreeCubesResearch.XS.Tri
