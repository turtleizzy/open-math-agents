import Dec30STFraction

/-! Simple roots of a translated power and disjointness from a second translate. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {F : Type*} [Field F] {a b p k t d : ℕ} [CharP F p]

variable {e : ℕ} {x y r s z : F}

noncomputable def bin (x r : F) (e : ℕ) : F[X] := C x * (X^e-C r)

theorem bin_degree (x r : F) (e : ℕ) : (bin x r e).natDegree≤ e :=
  (natDegree_C_mul_le _ _).trans natDegree_X_pow_sub_C.le

theorem bin_ne (n : 0< e) (i : x≠0) (r : F) : bin x r e ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr i) (X_pow_sub_C_ne_zero n _)

theorem bin_eval (x r z : F) (e : ℕ) : (bin x r e).eval z=x*(z^e-r) := by
  rw [bin,eval_mul,eval_sub,eval_pow,eval_C,eval_C,eval_X]

theorem bin_root (n : 0< e) (q : e< p) (i : x≠0) (j : r≠0)
    (w : z^e=r) : rootMultiplicity z (bin x r e)=1 := by
  have h := bin_ne n i r
  rw [bin,rootMultiplicity_mul h,rootMultiplicity_C,zero_add]
  have b : (X^e-C r)≠0 := X_pow_sub_C_ne_zero n _
  have v : IsRoot (X^e-C r) z := by simp [IsRoot,w]
  have u : z≠0 := by rintro rfl; rw [zero_pow n.ne'] at w; exact j w.symm
  have t : ¬(derivative (X^e-C r)).IsRoot z := by
    unfold IsRoot
    rw [map_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X]
    apply mul_ne_zero _ (pow_ne_zero _ u)
    exact mt (CharP.cast_eq_zero_iff F p e).mp (Nat.not_dvd_of_pos_of_lt n q)
  exact le_antisymm (not_lt.mp (fun g => t ((one_lt_rootMultiplicity_iff_isRoot b).mp g).2))
    ((rootMultiplicity_pos b).mpr v)

theorem bin_pair (n : 0< e) (q : e< p) (i : x≠0) (l : y≠0) (j : r≠0)
    (v : r≠s) (w : z^e=r) (m : ℕ) :
    rootMultiplicity z (bin x r e * (bin y s e)^m)=1 := by
  have h : ¬IsRoot (bin y s e) z := by
    rw [IsRoot,bin_eval,w]
    exact mul_ne_zero l (sub_ne_zero.mpr v)
  rw [times_power (bin_ne n l s) (bin_ne n i r),bin_root n q i j w,
    rootMultiplicity_eq_zero h,mul_zero,add_zero]

#print axioms bin_pair

end ThreeCubesResearch.ST
