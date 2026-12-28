import Dec27CREstimateEval

/-! The relative perturbation of each cubic factor is at most
4 C / |r|. -/
namespace ThreeCubesResearch.CubicBalance.CREstimate
open NormGrid EisensteinResidual QuadraticAlgebra

noncomputable section
variable {n C D r : ℤ} {U : Vec ℤ}

theorem G_small {z : ℂ} (hz : z^3=(n:ℂ)) (h : Data n C D U)
    (q : (|n|+2)*D<C) (hr : 1≤|r|) :
    ‖eva z (G n C D r)-3*(C:ℂ)^2*r^2‖≤12*(C:ℝ)^3*|(r:ℝ)| := by
  have hD := root_small hz h q
  have pc : 0<(C:ℝ) := by exact_mod_cast h.cpos
  have pr : 1≤|(r:ℝ)| := by exact_mod_cast hr
  have up : ‖(C:ℂ)+D*z‖ ≤ 2*(C:ℝ) := by
    apply (norm_add_le ..).trans
    rw [Complex.norm_intCast,abs_of_pos pc]
    linarith
  have low : ‖(C:ℂ)-D*z‖ ≤ 2*(C:ℝ) := by
    apply (norm_sub_le ..).trans
    rw [Complex.norm_intCast,abs_of_pos pc]
    linarith
  rw [evG hz,add_sub_cancel_left,_root_.norm_mul,norm_pow]
  calc
    _ ≤ (2*(C:ℝ))^2 * (2*C) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (show 0≤(C:ℝ)^3 by positivity) (sub_nonneg.mpr pr)]

theorem P_small {z : ℂ} (hz : z^3=(n:ℂ)) (h : Data n C D U)
    (q : (|n|+2)*D<C) (hr : 1≤|r|) :
    ‖ev z (lifted (block n C D r U))-3*(C:ℂ)*r^2‖≤12*(C:ℝ)^2*|(r:ℝ)| := by
  have hD := root_small hz h q
  have hu := U_small hz h hD
  have pc : 0<(C:ℝ) := by exact_mod_cast h.cpos
  have pr : 1≤|(r:ℝ)| := by exact_mod_cast hr
  have hj : ‖emb (J 0 1)‖≤2 := by
    have he := norm_emb (J 0 1)
    rw [norm_J] at he
    norm_num at he
    nlinarith
  have up : ‖(C:ℂ)+D*z‖ ≤ 2*(C:ℝ) := by
    apply (norm_add_le ..).trans
    rw [Complex.norm_intCast,abs_of_pos pc]
    linarith
  have hl : ‖(C:ℂ)^2-C*(D*z)+(D*z)^2‖≤3*(C:ℝ)^2 := by
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_sub_le ..) le_rfl).trans
    rw [norm_pow,_root_.norm_mul,Complex.norm_intCast,abs_of_pos pc,norm_pow]
    nlinarith [_root_.norm_nonneg ((D:ℂ)*z)]
  rw [evP hz,add_assoc,add_sub_cancel_left]
  apply (norm_add_le ..).trans
  rw [_root_.norm_mul,_root_.norm_mul,_root_.norm_mul,Complex.norm_intCast]
  calc
    _ ≤ 3*(C:ℝ)^2+2*|(r:ℝ)| *(2*C)*(2*C) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (C:ℝ)) (sub_nonneg.mpr pr)]

theorem estimate {n a e : ℤ} (P : Vec ℂ) (pa : 0≤a) (pe : e≤a)
    (h : ∀ z : ℂ, z^3=(n:ℂ) → ‖ev z P-a‖≤(e:ℝ)) :
    ‖N (n:ℂ) P-(a:ℂ)^3‖≤7*(e:ℝ)*a^2 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (n:ℂ) (by decide : 0<3)
  rw [cubic_prod hz]
  have hx := h z hz
  have hy := h (z*w) (by rw [mul_pow,hz,w_cube,mul_one])
  have ht := h (z*w^2) (by rw [mul_pow,hz,←pow_mul,Nat.mul_comm,pow_mul,w_cube,one_pow,mul_one])
  simpa using triple_bound (a:=(a:ℝ)) (e:=(e:ℝ))
    (by exact_mod_cast pa) (by exact_mod_cast pe)
    (by simpa using hx : ‖ev z P-(↑(a:ℝ):ℂ)‖≤(e:ℝ))
    (by simpa using hy : ‖ev (z*w) P-(↑(a:ℝ):ℂ)‖≤(e:ℝ))
    (by simpa using ht : ‖ev (z*w^2) P-(↑(a:ℝ):ℂ)‖≤(e:ℝ))

#print axioms G_small
#print axioms P_small
#print axioms estimate
end
end ThreeCubesResearch.CubicBalance.CREstimate
