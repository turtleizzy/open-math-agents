import HBMTranslatedFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum

/-! The one-dimensional incomplete-character estimate in the passage from
(2.13) to (2.14) of Heath-Brown and Moroz. The constant below is explicit. -/
namespace ThreeCubesResearch.HBMTranslatedInterval
open ZMod AddChar
open scoped BigOperators
variable {q : ℕ} [NeZero q]

noncomputable def segment (L : ℕ) (a b : ZMod q) : ℂ :=
  ∑ j ∈ Finset.range L, stdAddChar (a*(b+(j:ZMod q)))

theorem chord (j : ℤ) (hj : |(j:ℝ)| ≤ (q:ℝ)/2) :
    4*|(j:ℝ)|/q ≤ ‖stdAddChar (j:ZMod q)-1‖ := by
  have hp : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  let x : ℝ := Real.pi*(j:ℝ)/q
  have ax : |x|=Real.pi*|(j:ℝ)|/q := by
    simp [x,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hp]
  have small : |x|≤Real.pi/2 := by
    rw [ax,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hj Real.pi_pos.le]
  have ss := Real.mul_abs_le_abs_sin small
  rw [ax] at ss
  have lower : 2*|(j:ℝ)|/q ≤ |Real.sin x| := by
    convert ss using 1
    field_simp [Real.pi_pos.ne',hp.ne']
  have ph : (2*(Real.pi:ℂ)*Complex.I*j/q)=Complex.I*((2*x:ℝ):ℂ) := by
    dsimp only [x]
    push_cast
    ring
  rw [stdAddChar_coe,ph,Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [mul_div_cancel_left₀ x (by norm_num : (2:ℝ)≠0),Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : 0<(2:ℝ))]
  calc
    4*|(j:ℝ)|/q=2*(2*|(j:ℝ)|/q) := by ring
    _ ≤ _ := by gcongr

theorem segment_geometric (L : ℕ) (a b : ZMod q) :
    segment L a b=stdAddChar (a*b)*(∑ j ∈ Finset.range L, stdAddChar a^j) := by
  rw [segment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add,map_add_eq_mul]
  congr 1
  simpa only [nsmul_eq_mul,mul_comm] using (map_nsmul_eq_pow (stdAddChar (N:=q)) j a)

theorem norm_segment (L : ℕ) (j : ℤ) (b : ZMod q) (hj : j≠0) (hq : |(j:ℝ)|≤(q:ℝ)/2) :
    ‖segment L (j:ZMod q) b‖ ≤ min (L:ℝ) ((q:ℝ)/(2*|(j:ℝ)|)) := by
  have hp : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have jp : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  let chi := stdAddChar (j:ZMod q)
  have nc : ‖chi‖=1 := Circle.norm_coe _
  have ng := congrArg norm (geom_sum_mul chi L)
  rw [norm_mul] at ng
  have num : ‖chi^L-1‖≤2 := by
    calc
      _ ≤ ‖chi^L‖+‖(1:ℂ)‖ := norm_sub_le ..
      _ = _ := by norm_num [nc]
  have chord_bound := chord j hq
  change 4*|(j:ℝ)|/q ≤ ‖chi-1‖ at chord_bound
  have key := (mul_le_mul_of_nonneg_left chord_bound (norm_nonneg (∑ i ∈ Finset.range L,chi^i))).trans (ng.le.trans num)
  rw [segment_geometric,norm_mul,show ‖stdAddChar ((j:ZMod q)*b)‖=1 from Circle.norm_coe _,one_mul]
  change ‖∑ i ∈ Finset.range L,chi^i‖ ≤ _
  apply le_min
  · exact (norm_sum_le _ _).trans (by simp [nc])
  · apply (le_div_iff₀ (mul_pos (by norm_num) jp)).2
    rw [div_eq_mul_inv,←mul_assoc] at key
    have k := (div_le_iff₀ hp).mp (show (‖∑ i ∈ Finset.range L,chi^i‖*(4*|(j:ℝ)|))/q≤2 by simpa [div_eq_mul_inv,mul_assoc] using key)
    nlinarith only [k]

#print axioms norm_segment
end ThreeCubesResearch.HBMTranslatedInterval
