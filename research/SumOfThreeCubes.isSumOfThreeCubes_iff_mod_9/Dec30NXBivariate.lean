import Dec30NXSurface

/-! The monic equation in the first variable yields a short polynomial for the eleventh power on the curve. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Root.Runge

abbrev Bi := Polynomial (Polynomial ℚ)

noncomputable def ev (w : ℝ) := eval₂RingHom (algebraMap ℚ ℝ) w
noncomputable def val (x w : ℝ) := eval₂RingHom (ev w) x

@[simp] theorem ev_C (w : ℝ) (u : ℚ) : ev w (C u)=(u:ℝ) := by
  change eval₂ (algebraMap ℚ ℝ) w (C u)=_
  simp

@[simp] theorem ev_X (w : ℝ) : ev w X=w := eval₂_X _ _

@[simp] theorem val_C (x w : ℝ) (u : ℚ[X]) : val x w (C u)=ev w u := eval₂_C _ _
@[simp] theorem val_X (x w : ℝ) : val x w X=x := eval₂_X _ _

theorem ev_zero (u : ℚ[X]) : ev 0 u=(u.coeff 0:ℝ) := by
  change eval₂ (algebraMap ℚ ℝ) 0 u=_
  rw [eval₂_at_zero]
  simp

theorem ev_cont (u : ℚ[X]) : Continuous (fun w => ev w u) := by
  change Continuous (fun w => eval₂ (algebraMap ℚ ℝ) w u)
  simp_rw [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow _)

theorem val_eq (M : Bi) (hm : M.natDegree<5) (x w : ℝ) :
    val x w M=∑ i ∈ Finset.range 5, ev w (M.coeff i)*x^i := by
  change eval₂ (ev w) x M=_
  rw [eval₂_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono hm) ?_
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < i),map_zero,zero_mul]

noncomputable def rest (n Q : ℚ) : Bi :=
    C (C (11*n)*X)*X^3+C (C (-14*n)-C Q*X)*X^2+
    C (C Q+C (18*n^2)*X^2)*X+C (-C (n^2)*X-C (n*Q)*X^2)

noncomputable def fp (n Q : ℚ) : Bi := X^5+rest n Q
noncomputable def gp (n Q : ℚ) : Bi :=
    X^4+C (C (11*n)*X)*X^2+C (C (-14*n)-C Q*X)*X+C (C Q+C (18*n^2)*X^2)

theorem rest_lt (n Q : ℚ) : (rest n Q).natDegree<5 := by
  unfold rest
  compute_degree!

theorem fp_monic (n Q : ℚ) : (fp n Q).Monic := by
  apply (monic_X_pow _).add_of_left
  exact degree_lt_degree (by rw [natDegree_X_pow]; exact rest_lt n Q)

theorem fp_degree (n Q : ℚ) : (fp n Q).natDegree=5 := by
  rw [fp,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact rest_lt n Q)]
  rw [natDegree_X_pow]

theorem fp_value (n Q : ℚ) (x w : ℝ) : val x w (fp n Q)=F n Q x w := by
  simp [fp,rest,F,a,b,d]
  ring

theorem gp_value (n Q : ℚ) (x w : ℝ) : val x w (gp n Q)=G n Q x w := by
  simp [gp,G]
  ring

noncomputable def rem11 (n Q : ℚ) : Bi := (gp n Q)^11 %ₘ fp n Q

theorem rem11_lt (n Q : ℚ) : (rem11 n Q).natDegree<5 := by
  have h : fp n Q≠1 := by
    intro e
    have i := fp_degree n Q
    rw [e,natDegree_one] at i
    contradiction
  simpa [rem11,fp_degree] using natDegree_modByMonic_lt ((gp n Q)^11) (fp_monic n Q) h

theorem rem11_value (n Q : ℚ) (x w : ℝ) (h : F n Q x w=0) :
    val x w (rem11 n Q)=G n Q x w^11 := by
  rw [rem11,modByMonic_eq_sub_mul_div,map_sub,map_mul,map_pow,gp_value,fp_value,h,zero_mul,sub_zero]

theorem rem11_origin (n Q : ℚ) (hq : Q≠0) : ((rem11 n Q).coeff 0).coeff 0≠0 := by
  have i := rem11_value n Q 0 0 (zero _ _)
  change eval₂ (ev 0) 0 (rem11 n Q)=_ at i
  rw [eval₂_at_zero,ev_zero] at i
  intro z
  simp [z,G] at i
  exact pow_ne_zero 11 (show (Q:ℝ)≠0 by exact_mod_cast hq) i.symm

#print axioms ev_cont
#print axioms val_eq
#print axioms rem11_lt
#print axioms rem11_value
#print axioms rem11_origin
end Root.Runge

end ThreeCubesResearch.NX
