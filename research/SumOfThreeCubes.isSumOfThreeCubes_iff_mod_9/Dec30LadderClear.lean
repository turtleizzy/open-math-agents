import Dec30LadderBezout

/-! Clearing a fixed denominator in a homogeneous evaluation. -/
namespace ThreeCubesResearch.Ladder

open Polynomial Finset

def height (d : Sample) : ℤ := max |d.x| |d.y|

theorem height_nn (d : Sample) : 0≤ height d :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem height_pos {d : Sample} (n : d.x≠0) : 0< height d :=
  (abs_pos.mpr n).trans_le (le_max_left _ _)

def Bounded (l : ℕ) (P : ℚ[X]) : Prop :=
  ∃ L K : ℤ, 0< L ∧ 0≤ K ∧ ∀ d : Sample, d.x≠0 →
    ∃ u : ℤ, (u:ℚ)=L*(d.x:ℚ)^l*P.eval (dir d) ∧ |u|≤ K*height d^l

variable {l i : ℕ} {P Q : ℚ[X]}

theorem Bounded.plus (h : Bounded l P) (k : Bounded l Q) : Bounded l (P+Q) := by
  obtain ⟨M,A,m,a,p⟩ := h
  obtain ⟨N,B,n,b,q⟩ := k
  refine ⟨M*N,N*A+M*B,by positivity,by positivity,fun d s => ?_⟩
  obtain ⟨u,e,r⟩ := p d s
  obtain ⟨v,f,t⟩ := q d s
  refine ⟨N*u+M*v,?_,?_⟩
  · push_cast
    rw [e,f,eval_add]
    ring
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos n,abs_of_pos m]
    linarith [mul_le_mul_of_nonneg_left r n.le,mul_le_mul_of_nonneg_left t m.le]

theorem bounded_mono (a : ℚ) (h : i≤ l) : Bounded l (C a*X^i) := by
  refine ⟨(a.den:ℤ),|a.num|,by exact_mod_cast a.den_pos,abs_nonneg _,fun d s => ?_⟩
  have n : (d.x:ℚ)≠0 := by exact_mod_cast s
  have e : (a.num:ℚ)=(a.den:ℚ)*a := by
    rw [←Rat.num_div_den a]
    simp
  refine ⟨a.num*(d.x^(l-i)*d.y^i),?_,?_⟩
  · rw [eval_mul,eval_C,eval_pow,eval_X,dir,div_pow]
    push_cast
    rw [e,show (d.x:ℚ)^l=(d.x:ℚ)^(l-i)*(d.x:ℚ)^i by rw [←pow_add,Nat.sub_add_cancel h]]
    field_simp
  · rw [abs_mul,abs_mul,abs_pow,abs_pow]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg d.x) (le_max_left |d.x| |d.y|) (l-i))
      (pow_le_pow_left₀ (abs_nonneg d.y) (le_max_right |d.x| |d.y|) i)
      (by positivity) (pow_nonneg (height_nn d) _)).trans
    rw [←pow_add,Nat.sub_add_cancel h]
    exact le_rfl

theorem bounded (h : P.natDegree≤ l) : Bounded l P := by
  have aux (s : Finset ℕ) (v : ∀ i ∈ s, i≤ l) :
      Bounded l (∑ i ∈ s, C (P.coeff i)*X^i) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using bounded_mono 0 (show 0≤ l by omega)
    | @insert i s n ih =>
      rw [sum_insert n]
      exact (bounded_mono _ (v _ (mem_insert_self i s))).plus
        (ih (fun j m => v j (mem_insert_of_mem m)))
  rw [P.as_sum_range_C_mul_X_pow]
  exact aux _ (fun i w => (Nat.le_of_lt_succ (mem_range.mp w)).trans h)

#print axioms bounded

end ThreeCubesResearch.Ladder
