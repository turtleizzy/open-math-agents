import Dec30SieveWeight

/-! The restricted local weights have zero mean and a controlled second moment. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable (S : Finset ℕ)

theorem box_linear {c d : ℝ} {h : Plane} (p : ℕ)
    (l : ∀ x, f x=c*g x+d*h x) :
    box p p f = c*box p p g + d*box p p h := by
  unfold box
  simp_rw [l,Finset.sum_add_distrib,←Finset.mul_sum]

variable [hp : Fact p.Prime]

theorem mask_box :
    box p p (mask S p) = mass S p ^ 2 * (p:ℝ)^2 := by
  have b : (p:ℝ)≠0 := by exact_mod_cast hp.out.ne_zero
  by_cases h : p ∈ S
  · rw [mask,mass,if_pos h,if_pos h,clean_box,thin]
    field_simp
  simp [mask,mass,h,box,pow_two]

theorem zero_wave :
    box p p (mask S p * wave S p) = 0 := by
  have i (x : ℕ × ℕ) : (mask S p * wave S p) x =
      (1/(p:ℝ))*mask S p x+(-coeff S p)*flag p x := by
    rw [Pi.mul_apply,wave,flag]
    split
    · rename_i u
      have m : mask S p x=1 := by
        by_cases h : p ∈ S
        · rw [mask,if_pos h,clean_of_flag x u]
        simp [mask,h]
      rw [m]
      ring
    ring
  rw [box_linear p i,mask_box,flag_box]
  have b : (p:ℝ)≠0 := by exact_mod_cast hp.out.ne_zero
  have c : (p:ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.ne_one)
  by_cases h : p ∈ S <;> simp only [mass,coeff,h,ite_true,ite_false,thin] <;>
    field_simp <;> ring

theorem square_box :
    box p p (mask S p * wave S p * wave S p) =
      (1/(p:ℝ))*(coeff S p-1/p) * (mass S p ^ 2 * (p:ℝ)^2) := by
  have i (x : ℕ × ℕ) : (mask S p * wave S p * wave S p) x =
      (1/(p:ℝ)*(coeff S p-1/p))*mask S p x +
      (2/p-coeff S p)*(mask S p * wave S p) x := by
    simp only [Pi.mul_apply,wave,flag]
    split <;> ring
  rw [box_linear p i,mask_box,zero_wave,mul_zero,add_zero]

theorem zero_mean : mean p (mask S p * wave S p)=0 := by rw [mean,zero_wave,zero_div]

theorem mask_mean : mean p (mask S p) = mass S p ^ 2 := by
  have b : (p:ℝ)≠0 := by exact_mod_cast hp.out.ne_zero
  rw [mean,mask_box,mul_div_cancel_right₀ _ (pow_ne_zero _ b)]

#print axioms zero_mean
#print axioms mask_mean
#print axioms square_box

end

end ThreeCubesResearch.Sieve
