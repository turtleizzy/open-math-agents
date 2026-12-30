import Dec30NXStepJet

/-! Encoding coefficients in a short rectangular set of powers of the variable and its Frobenius. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {a b p : ℕ}

abbrev Slot (a b : ℕ) := Fin a × Fin b

noncomputable def shape (p : ℕ) (c : Slot a b → F) : F[X] :=
  ∑ e, C (c e)*((X^p)^e.2.val*X^e.1.val)

theorem inject_exp (w : a≤p) {i j : Slot a b}
    (e : p*i.2.val+i.1.val=p*j.2.val+j.1.val) : i=j := by
  have v := i.1.isLt
  have u := j.1.isLt
  have t : i.2.val=j.2.val := by
    by_contra! h
    rcases Nat.lt_or_gt_of_ne h with l|l
    · have f := Nat.mul_le_mul_left p (show i.2.val+1≤j.2.val by omega)
      rw [Nat.mul_add,Nat.mul_one] at f
      omega
    have f := Nat.mul_le_mul_left p (show j.2.val+1 ≤ i.2.val by omega)
    rw [Nat.mul_add,Nat.mul_one] at f
    omega
  rw [t] at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext t)

theorem shape_ne (w : a≤p) {c : Slot a b → F} (h : c≠0) : shape p c≠0 := by
  obtain ⟨i,l⟩ := Function.ne_iff.mp h
  intro f
  have g := congrArg (fun P : F[X] => P.coeff (p*i.2.val+i.1.val)) f
  change (shape p c).coeff _ = (0:F[X]).coeff _ at g
  rw [shape,finsetSum_coeff,Finset.sum_eq_single_of_mem i (mem_univ _)] at g
  · rw [←pow_mul,←pow_add,coeff_C_mul_X_pow,if_pos rfl,coeff_zero] at g
    exact l g
  intro j _ m
  rw [←pow_mul,←pow_add,coeff_C_mul_X_pow,if_neg (fun t => m (inject_exp w t).symm)]

theorem shape_bound (p : ℕ) (c : Slot a b → F) :
    (shape p c).natDegree ≤ a+p*b := by
  unfold shape
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [←pow_mul,←pow_add,natDegree_X_pow]
  have w := Nat.mul_le_mul_left p i.2.isLt.le
  omega

#print axioms shape_ne
#print axioms shape_bound

end Step

end ThreeCubesResearch.NX
