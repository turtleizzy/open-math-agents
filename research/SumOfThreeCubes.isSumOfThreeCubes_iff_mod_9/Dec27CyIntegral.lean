import Dec27CyBoth

/-! The progression gives integer scalars. A simultaneous strict bound would give a representation. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

open Unscaled

variable {n m S : ℤ} {A B C : Vec ℤ}

theorem integer_ratio (h : Adjustable n m S A B C) (k : ℕ) :
    ∃ r : ℤ, ∀ j : ℤ, let x := N n A
                     let y := N n B
                     let t := r+(x*y)^(k+1)*j
                     let s := Total S m (x*y) t
                     let D := vary n A B C (m*t)
                     triple n A B D = base s 1 ∧
                       ∃ w : ℤ, ratio n s A B D = 1-3*m*x*(x*y)^k*w := by
  obtain ⟨r,hr⟩ := h.cancel (k+1)
  refine ⟨r,fun j => ?_⟩
  dsimp
  refine ⟨vary_prod h.initial.product _,?_⟩
  obtain ⟨w,hw⟩ := hr j
  refine ⟨w,?_⟩
  unfold current at hw
  unfold ratio Total
  rw [hw]
  have hy : (↑(N n B):ℚ)≠0 := by exact_mod_cast right_ne_zero_of_mul h.nonzero
  push_cast
  rw [pow_succ]
  field_simp

theorem on_target (h : Result n m S A B C)
    (hd : N n B ∣ 3*error n S A B C)
    (hs : |3*error n S A B C| < |N n B|) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  have he : 3*error n S A B C=0 := by
    by_contra nz
    exact hs.not_ge (Int.le_of_dvd (abs_pos.mpr nz) ((abs_dvd_abs ..).mpr hd))
  have e := h.decode
  rw [show error n S A B C=0 by omega,mul_zero,add_zero] at e
  exact ⟨_,_,_,e⟩

#print axioms integer_ratio
#print axioms on_target

end
end ThreeCubesResearch.CycleMatrix
