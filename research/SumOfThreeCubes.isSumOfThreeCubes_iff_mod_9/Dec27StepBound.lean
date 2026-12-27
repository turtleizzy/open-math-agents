import Dec27StepAuxiliary

/-! An explicit upper bound for a nonzero cubic character fiber. -/
namespace ThreeCubesResearch.CubicStep
open Polynomial
noncomputable section

variable {p m : ℕ} [Fact p.Prime]

theorem fiber_bound (f : (ZMod p)[X]) (a u : ZMod p) (hm : p=3*m+1)
    (hp : 3000012<p) (hf : f≠0) (he : f.natDegree≤6)
    (ha : ¬3∣rootMultiplicity a f) (hu : u≠0) :
    600*(Finset.univ.filter fun x => (f.eval x)^m=u).card ≤ 1000000+204*p := by
  obtain ⟨c,hc,hL⟩ := low_solution (a:=1000000) (b:=201) f a u m he rfl rfl
  let P := ∑ i, C (c i)*auxTerm p m a f i
  have hn : P≠0 := aux_ne a f hm (by omega) hf he ha c hc
  have hd : P.natDegree≤1000000+204*p :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (deg_aux _ _ _ hm rfl he)
  refine le_trans (card_mul_le_natDegree_of_uniform_rootMultiplicity P hn _
    (by decide : 0<600) ?_) hd
  intro x hx'
  have hx := (Finset.mem_filter.mp hx').2
  have hfx : f.eval x≠0 := by
    intro h
    rw [h,zero_pow (show m≠0 by omega)] at hx
    exact hu hx.symm
  apply op_vanishing hfx _ (by omega)
  intro k hk
  unfold P
  rw [op_iterate_sum]
  have hy := congrArg (eval x) (hL k hk)
  simp only [eval_finsetSum,eval_mul,eval_zero,eval_op_term f a u x k _ hx] at hy ⊢
  exact hy

#print axioms fiber_bound
end
end ThreeCubesResearch.CubicStep
