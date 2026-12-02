import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! An exact, compact, continuous partition of unity for logarithmic
unit coordinates. It has no fundamental-parallelepiped boundary jump. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeUnitWindow
open Finset
open scoped Classical

def tent (x : ℝ) := max 0 (1-|x|)

def indices (x : ℝ) : Finset ℤ := {-Int.floor x,-Int.floor x-1}

theorem outside (x : ℝ) (z : ℤ) (hz : z∉indices x) : tent (x+z)=0 := by
  have a : (Int.floor x:ℝ)≤x := Int.floor_le _
  have b : x<(Int.floor x:ℝ)+1 := Int.lt_floor_add_one _
  have un : z≠ -Int.floor x := by intro eq;apply hz;simp [indices,eq]
  have vn : z≠ -Int.floor x-1 := by intro eq;apply hz;simp [indices,eq]
  apply max_eq_left
  rcases le_total (-Int.floor x) z with h|h
  · have h1 : -Int.floor x+1≤z := by omega
    have hr : -(Int.floor x:ℝ)+1≤z := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)];linarith
  · have h1 : z≤ -Int.floor x-2 := by omega
    have hr : (z:ℝ)≤ -(Int.floor x:ℝ)-2 := by exact_mod_cast h1
    rw [abs_of_nonpos (by linarith)];linarith

theorem one_dim (x : ℝ) : ∑ z∈indices x,tent (x+z)=1 := by
  have a : (Int.floor x:ℝ)≤x := Int.floor_le _
  have b : x<(Int.floor x:ℝ)+1 := Int.lt_floor_add_one _
  have neq : -Int.floor x≠ -Int.floor x-1 := by omega
  rw [indices,sum_pair neq]
  simp only [tent,Int.cast_neg,Int.cast_sub,Int.cast_one]
  rw [abs_of_nonneg (show 0≤x+ -(Int.floor x:ℝ) by linarith),
    abs_of_nonpos (show x+(-(Int.floor x:ℝ)-1)≤0 by linarith)]
  rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

def window {ι : Type*} [Fintype ι] (x : ι→ℝ) := ∏ i,tent (x i)

theorem partition {ι : Type*} [Fintype ι] (x : ι→ℝ) :
    ∑' n : ι→ℤ,window (fun i => x i+n i)=1 := by
  let U := Fintype.piFinset (fun i => indices (x i))
  rw [tsum_eq_sum (s:=U) (fun n out => by
    have h : ∃ i,n i∉indices (x i) := by
      by_contra! all;exact out (Fintype.mem_piFinset.2 all)
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (outside (x i) (n i) hi))]
  change (∑ n∈Fintype.piFinset (fun i => indices (x i)),∏ i,tent (x i+n i))=1
  rw [←prod_univ_sum (fun i => indices (x i)) (fun i (n : ℤ) => tent (x i+n))]
  simp only [one_dim,prod_const_one]

#print axioms partition
end ThreeCubesResearch.HBMTranslatedHeckeUnitWindow
