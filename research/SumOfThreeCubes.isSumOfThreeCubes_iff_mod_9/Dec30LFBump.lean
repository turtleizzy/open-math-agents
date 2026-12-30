import Mathlib
import HBMTranslatedGridParseval

/-! A compactly supported quartic weight on the cyclic frequency group. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

abbrev Point (q : ℕ) := Fin 3 → ZMod q
variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

def hill (r x : ℤ) : ℝ := (max 0 ((r:ℝ)^2-(x:ℝ)^2))^2

def bump (r : ℤ) (a : ZMod q) : ℝ := hill r a.valMinAbs

theorem centered_le (a : ZMod q) (x : ℤ) (h : a = (x:ZMod q)) :
    |a.valMinAbs| ≤ |x| := by
  have l := (valMinAbs_mem_Ioc a).1
  have u := (valMinAbs_mem_Ioc a).2
  by_cases s : x*2 ∈ Set.Ioc (-(q:ℤ)) q
  · rw [(valMinAbs_spec a x).mpr ⟨h,s⟩]
  simp only [Set.mem_Ioc] at s
  rw [abs_eq_max_neg,abs_eq_max_neg]
  omega

theorem bump_max (a : ZMod q) (x r : ℤ) (h : a = (x:ZMod q)) :
    hill r x ≤ bump r a := by
  have e : |(a.valMinAbs:ℝ)| ≤ |(x:ℝ)| := by exact_mod_cast centered_le a x h
  have l := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,sq_abs] at l
  unfold bump hill
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left l _)) 2

omit [NeZero q] in
theorem bump_nn (r : ℤ) (a : ZMod q) : 0 ≤ bump r a := sq_nonneg _

omit [NeZero q] in
theorem bump_pos (p : 0 < r) : 0 < bump r (0 : ZMod q) := by
  simp only [bump,valMinAbs_zero,hill,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero,max_eq_right (sq_nonneg _)]
  positivity

omit [NeZero q] in
theorem bump_support (p : 0 < r) (f : bump r a ≠ 0) : |a.valMinAbs| < r := by
  by_contra! e
  have l : (r:ℝ) ≤ |(a.valMinAbs:ℝ)| := by exact_mod_cast e
  have s := pow_le_pow_left₀ (by positivity) l 2
  rw [sq_abs] at s
  exact f (by rw [bump,hill,max_eq_left (sub_nonpos.mpr s)];norm_num)

theorem hill_formula (p : |x| ≤ r) : hill r x = ((r:ℝ)^2-(x:ℝ)^2)^2 := by
  have l : |(x:ℝ)| ≤ (r:ℝ) := by exact_mod_cast p
  have s := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at s
  rw [hill,max_eq_right (sub_nonneg.mpr s)]

#print axioms bump_max
#print axioms bump_support

end
end ThreeCubesResearch.LF
