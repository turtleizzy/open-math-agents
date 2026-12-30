import Dec30LFSymbol

/-! Frequency support and positivity for the correlation of the two weights. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

def cross (f g : Point q → ℝ) (x : Point q) : ℝ := ∑ v, f v*g (v+x)

theorem one_sum (f g : Point q → ℝ) (u x : Point q) :
    char u x * (wave f u * conj (wave g u)) =
      ∑ v, ∑ w, ((f v:ℂ)*g w)*(char u (v+x)*conj (char u w)) := by
  unfold wave
  simp only [map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,chi_add]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  ring

theorem correlation (f g : Point q → ℝ) (x : Point q) :
    (∑ u, char u x * (wave f u * conj (wave g u))) =
      (q:ℂ)^3 * cross f g x := by
  simp_rw [one_sum]
  rw [sum_comm,cross,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp_rw [←mul_sum,chi_orth]
  rw [sum_eq_single (v+x)]
  · rw [if_pos rfl,Complex.ofReal_mul]
    ring
  · intro w _ h
    rw [if_neg (Ne.symm h),mul_zero]
  simp

theorem cross_nonneg (p : 0 < r) (x : Point q) : 0 ≤ cross (weight r) (base r) x :=
  sum_nonneg fun _ _ => mul_nonneg ((base_nn _ _).trans (weight_ge p _)) (base_nn _ _)

theorem cross_positive (p : 0 < r) : 0 < cross (weight r) (base r) (0 : Point q) := by
  have h := base_pos (q:=q) p
  apply sum_pos' (fun _ _ => mul_nonneg ((base_nn _ _).trans (weight_ge p _)) (base_nn _ _))
  exact ⟨0,mem_univ _,mul_pos (h.trans_le (weight_ge p _)) (by simpa using h)⟩

theorem cross_support (p : 0 < r) (h : cross (weight r) (base r) v ≠ 0) : Within (2*r) v := by
  obtain ⟨w,_,e⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b,d⟩ := mul_ne_zero_iff.mp e
  intro i
  have s := weight_support p b i
  have l := base_support p d i
  have k : v i = (((w+v) i).valMinAbs - (w i).valMinAbs : ℤ) := by simp
  exact (centered_le _ _ k).trans ((abs_sub _ _).trans (by omega))

#print axioms correlation
#print axioms cross_positive
#print axioms cross_support

end
end ThreeCubesResearch.LF
