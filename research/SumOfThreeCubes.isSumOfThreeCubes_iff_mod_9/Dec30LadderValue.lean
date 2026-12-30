import Dec30LadderClear

/-! Two bounded integer coordinates above a rational point of the graph. -/
namespace ThreeCubesResearch.Ladder

open Polynomial

def sizeOut (d : Sample) := max |d.k| (|d.g| *height d)

theorem sizeOut_nn (d : Sample) : 0≤ sizeOut d :=
  (abs_nonneg _).trans (le_max_left _ _)

noncomputable def value (A B : ℚ[X]) (d : Sample) : ℚ :=
  (d.g:ℚ)*d.x*B.eval (dir d) - (d.k:ℚ)*A.eval (dir d)

variable {l : ℕ} {P Q A B : ℚ[X]} {d : Sample}

theorem bound_value (a : A.natDegree≤ l) (b : B.natDegree≤ l+1) :
    ∃ M K : ℤ, 0< M ∧ 0≤ K ∧ ∀ d : Sample, d.x≠0 → ∃ z : ℤ,
      (z:ℚ)=M*(d.x:ℚ)^l*value A B d ∧ |z|≤ K*sizeOut d*height d^l := by
  obtain ⟨M,S,m,s,h⟩ := bounded a
  obtain ⟨N,T,n,t,j⟩ := bounded b
  refine ⟨M*N,M*T+N*S,by positivity,by positivity,fun d p => ?_⟩
  obtain ⟨u,r,f⟩ := h d p
  obtain ⟨v,w,k⟩ := j d p
  refine ⟨M*d.g*v-N*d.k*u,?_,?_⟩
  · push_cast
    rw [r,w,value,pow_succ]
    ring
  · apply (abs_sub _ _).trans
    have hn := height_nn d
    simp only [abs_mul,abs_of_pos m,abs_of_pos n]
    have u1 : |d.g| *height d≤ sizeOut d := le_max_right _ _
    have u2 : |d.k|≤ sizeOut d := le_max_left _ _
    rw [pow_succ] at k
    calc
      _ ≤ M*|d.g| *(T*(height d^l*height d))+N*|d.k| *(S*height d^l) := by gcongr
      _ = M*T*(|d.g| *height d)*height d^l+N*S*|d.k| *height d^l := by ring
      _ ≤ M*T*sizeOut d*height d^l+N*S*sizeOut d*height d^l := by gcongr
      _ = _ := by ring

theorem value_eq (h : Fits P Q d) (A B : ℚ[X]) :
    value A B d * Q.eval (dir d) = (d.g:ℚ)*d.x*(A*P+B*Q).eval (dir d) := by
  unfold Fits at h
  rw [value,eval_add,eval_mul,eval_mul]
  linear_combination -A.eval (dir d)*h

theorem value_ne (n : d.x≠0) (g : d.g≠0) (h : Fits P Q d) (e : A*P+B*Q=1) :
    value A B d≠0 ∧ Q.eval (dir d)≠0 := by
  have l := value_eq h A B
  rw [e,eval_one,mul_one] at l
  exact mul_ne_zero_iff.mp (l.symm ▸ (show (d.g:ℚ)*d.x≠0 from
    mul_ne_zero (by exact_mod_cast g) (by exact_mod_cast n)))

#print axioms bound_value
#print axioms value_ne

end ThreeCubesResearch.Ladder
