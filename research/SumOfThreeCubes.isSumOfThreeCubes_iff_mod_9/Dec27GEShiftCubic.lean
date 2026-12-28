import Mathlib

/-! An elementary square-value lemma over prime fields. A derivative forces
the quotient by X^p-X to have smaller degree than the cubic permits. -/
namespace ThreeCubesResearch.GURec.State.Shift
open Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem divisible {g : (ZMod p)[X]} (h : ∀ x : ZMod p, eval x g=0) :
    (X^p-X) ∣ g := by
  let d : (ZMod p)[X] := X^p-X
  have dp : d.natDegree=p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq _ (Fact.out : p.Prime).one_lt
  have eq : g%d=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    · intro x
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      simp [d,h,ZMod.pow_card]
    · rw [ZMod.card]
      exact (natDegree_mod_lt g (show d.natDegree≠0 by rw [dp];exact (Fact.out : p.Prime).ne_zero)).trans_eq dp
  rw [EuclideanDomain.mod_eq_sub_mul_div] at eq
  exact ⟨g/d,sub_eq_zero.mp eq⟩

private theorem poly_degree {f h : (ZMod p)[X]} (hp : 17≤p) (df : f.natDegree=3)
    (e : X*(f^(p/2+1)+f)=(X^p-X)*h) :
    3<h.natDegree ∧ 4+h.natDegree<p := by
  have dg : (f^(p/2+1)+f).natDegree=(p/2+1)*3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_pow,df]
    rw [natDegree_pow,df]
    omega
  have ng : f^(p/2+1)+f≠0 := by
    intro hz
    rw [hz,natDegree_zero] at dg
    omega
  have nh : h≠0 := by
    intro hz
    rw [hz,mul_zero] at e
    exact mul_ne_zero X_ne_zero ng e
  have lt : 1<p := by omega
  have d := congrArg natDegree e
  rw [natDegree_X_mul ng,natDegree_mul (FiniteField.X_pow_card_sub_X_ne_zero _ lt) nh,
    FiniteField.X_pow_card_sub_X_natDegree_eq _ lt,dg] at d
  omega

private theorem derivative_eval {f h : (ZMod p)[X]} (k : ℕ)
    (e : X*(f^(k+1)+f)=(X^p-X)*h) (x : ZMod p) :
    eval x (X*f*(h-C (k:ZMod p)*(X*derivative f)))=0 := by
  have a := congrArg (eval x) e
  have b := congrArg (fun v => eval x (derivative v)) e
  simp only [eval_mul,eval_X,eval_add,eval_pow,eval_sub,ZMod.pow_card,
    sub_self,zero_mul,pow_succ] at a
  simp only [derivative_mul,map_sub,map_add,derivative_X,derivative_X_pow,
    derivative_pow_succ,eval_mul,eval_X,eval_add,eval_pow,eval_sub,eval_one,eval_C,
    ZMod.pow_card,ZMod.natCast_self,sub_self,zero_mul] at b
  rw [pow_succ] at b
  simp only [eval_mul,eval_X,eval_sub,eval_C]
  linear_combination x*eval x f*b-(eval x f+((k:ZMod p)+1)*x*eval x (derivative f))*a

theorem nonzero_square (hp : 17≤p) (f : (ZMod p)[X]) (df : f.natDegree=3) :
    ∃ x y : ZMod p, x≠0 ∧ y≠0 ∧ eval x f=y^2 := by
  by_contra! miss
  have van : ∀ x : ZMod p, eval x (X*(f^(p/2+1)+f))=0 := by
    intro x
    rw [eval_mul,eval_X,eval_add,eval_pow,pow_succ]
    by_cases hx : x=0
    · simp [hx]
    by_cases hf : eval x f=0
    · simp [hf]
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hf with h|h
    · obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp ((ZMod.euler_criterion p hf).mpr h)
      have hn : y≠0 := by intro e; rw [e] at hy; exact hf (by simpa using hy)
      exact (miss x y hx hn hy).elim
    · rw [h]
      ring
  obtain ⟨h,e⟩ := divisible van
  obtain ⟨lo,hi⟩ := poly_degree hp df e
  have dn : (C ((p/2:ℕ):ZMod p)*(X*derivative f)).natDegree≤3 := by
    refine (natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans ?_)
    rw [natDegree_X]
    have d := natDegree_derivative_le f
    omega
  have dh := natDegree_sub_eq_left_of_natDegree_lt (dn.trans_lt lo)
  have z : X*f*(h-C ((p/2:ℕ):ZMod p)*(X*derivative f))=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    · exact derivative_eval (p/2) e
    · rw [ZMod.card]
      refine (natDegree_mul_le ..).trans_lt ?_
      rw [dh]
      have d : (X*f).natDegree ≤ (X:(ZMod p)[X]).natDegree+f.natDegree := natDegree_mul_le
      rw [natDegree_X,df] at d
      omega
  have fn : f≠0 := by intro t; simp [t] at df
  rw [(mul_eq_zero.mp z).resolve_left (mul_ne_zero X_ne_zero fn),natDegree_zero] at dh
  omega

#print axioms nonzero_square
end ThreeCubesResearch.GURec.State.Shift
