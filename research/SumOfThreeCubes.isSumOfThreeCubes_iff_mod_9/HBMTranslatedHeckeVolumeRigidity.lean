import HBMTranslatedHeckeLatticeMainTerm

/-! Uniqueness of a cubic volume term and its vanishing under a
nontrivial ideal phase with the same lattice density as the norm scaling. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeVolumeRigidity
open Complex
open scoped Classical

theorem unique (A : ℝ→ℂ) {M N : ℂ} {C D T : ℝ}
    (first : ∀ Y : ℝ,T≤Y → ‖A Y-M*(Y:ℂ)^3‖≤C*Y^2)
    (second : ∀ Y : ℝ,T≤Y → ‖A Y-N*(Y:ℂ)^3‖≤D*Y^2) : M=N := by
  by_contra different
  have d : 0<‖M-N‖ := norm_pos_iff.2 (sub_ne_zero.2 different)
  let Y:=max (max T 1) ((C+D)/‖M-N‖+1)
  have ty : T≤Y := (le_max_left _ _).trans (le_max_left _ _)
  have yp : 0<Y := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have small:=add_le_add (second Y ty) (first Y ty)
  have eq : (M-N)*(Y:ℂ)^3=(A Y-N*(Y:ℂ)^3)-(A Y-M*(Y:ℂ)^3) := by ring
  have bound : ‖M-N‖*Y^3≤(C+D)*Y^2 := by
    calc
      _ = ‖(M-N)*(Y:ℂ)^3‖ := by rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]
      _ ≤ _ := (eq ▸ norm_sub_le _ _).trans (small.trans_eq (by ring))
  have h : ‖M-N‖*Y≤C+D := by
    apply le_of_mul_le_mul_right (a:=Y^2) _ (sq_pos_of_pos yp)
    calc
      _ = ‖M-N‖*Y^3 := by ring
      _ ≤ _ := bound
  have hh : (C+D)/‖M-N‖<Y := lt_of_lt_of_le (by linarith : (C+D)/‖M-N‖<(C+D)/‖M-N‖+1) (le_max_right _ _)
  have := (div_lt_iff₀ d).1 hh
  linarith [mul_comm Y ‖M-N‖]

theorem vanish (A B : ℝ→ℂ) {M phase : ℂ} {k C D : ℝ} (kp : 0<k) (non : phase≠1)
    (gross : ∀ Y : ℝ,1≤Y → ‖A Y-M*(Y:ℂ)^3‖≤C*Y^2)
    (subgrid : ∀ Y : ℝ,1≤Y → ‖B Y-(M/(k:ℂ)^3)*(Y:ℂ)^3‖≤D*Y^2)
    (rescale : ∀ Y : ℝ,1≤Y → B Y=phase*A (Y/k)) : M=0 := by
  have kn : (k:ℂ)≠0 := Complex.ofReal_ne_zero.2 kp.ne'
  have equal : M/(k:ℂ)^3=phase*M/(k:ℂ)^3 := by
    apply unique B (C:=D) (D:=‖phase‖*C/k^2) (T:=max k 1)
    · intro Y hy;exact subgrid Y ((le_max_right _ _).trans hy)
    · intro Y hy
      have y1:=(le_max_right _ _).trans hy
      have h:=gross (Y/k) ((one_le_div kp).2 ((le_max_left _ _).trans hy))
      rw [rescale Y y1]
      have e : phase*A (Y/k)-(phase*M/(k:ℂ)^3)*(Y:ℂ)^3=phase*(A (Y/k)-M*((Y/k:ℝ):ℂ)^3) := by
        push_cast;field_simp
      rw [e,norm_mul]
      apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq
      field_simp
  have m := (div_left_inj' (pow_ne_zero 3 kn)).1 equal
  apply (mul_eq_zero.1 (show (phase-1)*M=0 by linear_combination -m)).resolve_left (sub_ne_zero.2 non)

theorem vanish_after (A B : ℝ→ℂ) {M phase : ℂ} {k C D T U : ℝ} (kp : 0<k) (non : phase≠1)
    (gross : ∀ Y : ℝ,T≤Y → ‖A Y-M*(Y:ℂ)^3‖≤C*Y^2)
    (subgrid : ∀ Y : ℝ,U≤Y → ‖B Y-(M/(k:ℂ)^3)*(Y:ℂ)^3‖≤D*Y^2)
    (rescale : ∀ Y : ℝ,0<Y → B Y=phase*A (Y/k)) : M=0 := by
  have kn : (k:ℂ)≠0 := Complex.ofReal_ne_zero.2 kp.ne'
  have equal : M/(k:ℂ)^3=phase*M/(k:ℂ)^3 := by
    apply unique B (C:=D) (D:=‖phase‖*C/k^2) (T:=max (max (T*k) U) 1)
    · intro Y hy;exact subgrid Y ((le_max_right _ _).trans ((le_max_left _ _).trans hy))
    · intro Y hy
      have y1:=(le_max_right _ _).trans hy
      have h:=gross (Y/k) ((le_div_iff₀ kp).2 ((le_max_left _ _).trans ((le_max_left _ _).trans hy)))
      rw [rescale Y (zero_lt_one.trans_le y1)]
      have e : phase*A (Y/k)-(phase*M/(k:ℂ)^3)*(Y:ℂ)^3=phase*(A (Y/k)-M*((Y/k:ℝ):ℂ)^3) := by
        push_cast;field_simp
      rw [e,norm_mul]
      apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq
      field_simp
  have m := (div_left_inj' (pow_ne_zero 3 kn)).1 equal
  apply (mul_eq_zero.1 (show (phase-1)*M=0 by linear_combination -m)).resolve_left (sub_ne_zero.2 non)

#print axioms unique
#print axioms vanish
#print axioms vanish_after
end ThreeCubesResearch.HBMTranslatedHeckeVolumeRigidity
