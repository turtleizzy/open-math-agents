import Dec28SAPoint

/-! Integral spacing for both cancellations and the Padé comparison. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

def Grid (B x : ℝ) := ∃ m : ℤ, B*x = (m:ℝ)

theorem Grid.lower {B x : ℝ} (hg : Grid B x) (hb : 0 < B) (hx : x ≠ 0) :
    1 ≤ B*|x| := by
  obtain ⟨m,hm⟩ := hg
  have h : (m:ℝ) ≠ 0 := hm ▸ mul_ne_zero hb.ne' hx
  have hp : 0 < |m| := abs_pos.mpr (by exact_mod_cast h)
  rw [← abs_of_pos hb, ← abs_mul,hm]
  exact_mod_cast (show 1 ≤ |m| from hp)

theorem Grid.inv_bound {B x : ℝ} (hg : Grid B x) (hb : 0 < B) : |x⁻¹| ≤ B := by
  by_cases hx : x = 0
  · simpa [hx] using hb.le
  rw [abs_inv,← one_div, div_le_iff₀ (abs_pos.mpr hx)]
  exact hg.lower hb hx

namespace Point

variable {n : ℤ} (w : Point n)

theorem t_grid : Grid 32 w.t := inner_integral ..

theorem S_grid : Grid 1 w.S := ⟨ell w.M,one_mul _⟩

theorem shift_grid : Grid 96 w.shift := by
  obtain ⟨m,hm⟩ := w.t_grid
  refine ⟨96*diff w.M - rawC n w.k*(w.k^6+88*n*w.k^3-8*n^2)*m*ell w.M, ?_⟩
  have ep : 3*w.K^10*p w.X =
      (rawC n w.k:ℝ)*(w.K^6+88*(n:ℝ)*w.K^3-8*(n:ℝ)^2) := by
    unfold rawC p a v
    push_cast
    rw [w.X_eq]
    unfold K
    ring
  push_cast
  rw [← hm]
  unfold shift τ
  unfold K S Z at *
  linear_combination -32*w.t*(ell w.M:ℝ) * ep

theorem raw_r :
    ((scaleTwo n*(A n w.C w.D*w.m):ℤ):ℝ) = w.K^2*(alpha w.X*w.τ) := by
  push_cast
  exact raw_parameter w.seed w.m

theorem W_grid : Grid 1 w.W := by
  let r := scaleTwo n*(A n w.C w.D*w.m)
  refine ⟨27*w.k*(w.k^6+8*n^2)*r*diff w.M +
    ((5*w.k^3+4*n)*(w.k^6-44*w.k^3*n+16*n^2)-9*w.k*rawC n w.k*r^2)*ell w.M, ?_⟩
  have hr : (r:ℝ) = w.K^2*(alpha w.X*w.τ) := w.raw_r
  unfold rawC
  push_cast
  rw [hr,w.X_eq]
  unfold W shift p L F alpha a u v K S Z
  ring

theorem gap_grid : Grid 1536 w.gap := by
  obtain ⟨e,he⟩ := w.shift_grid
  obtain ⟨m,hm⟩ := w.t_grid
  obtain ⟨b,hb⟩ := w.W_grid
  refine ⟨16*(13063*w.k^6+258778*n*w.k^3-581081*n^2)*e -
    w.k*(-65315*w.k^6+2311498*n*w.k^3+23500000*n^2)*b*m, ?_⟩
  push_cast
  rw [← he,← hm,← hb,w.X_eq]
  unfold gap K padeB padeA
  ring

theorem P₀_grid : Grid 1 (w.K^21*P₀ w.X) := by
  refine ⟨16*(w.k^3-n)*(w.k^3+8*n)^2*(w.k^6+22*w.k^3*n+4*n^2)^2, ?_⟩
  push_cast
  rw [w.good.P₀_eq,w.X_eq]
  unfold K a b h
  ring

theorem defect_grid : Grid 1 w.defect := by
  obtain ⟨m,hm⟩ := w.P₀_grid
  obtain ⟨j,hj⟩ := w.W_grid
  refine ⟨w.d*j^2-m,?_⟩
  push_cast
  rw [← hj,← hm]
  unfold defect
  ring

theorem exceptional_grid (s : ℤ) :
    Grid 400 ((s:ℝ)^3 - (-27*w.K^3/80 - 8397*(n:ℝ)/400)) := by
  refine ⟨400*s^3+135*w.k^3+8397*n,?_⟩
  unfold K
  push_cast
  ring

#print axioms shift_grid
#print axioms W_grid
#print axioms gap_grid
#print axioms P₀_grid
#print axioms defect_grid
#print axioms exceptional_grid

end Point
end ThreeCubesResearch.CubicBalance.SkewAlgebra
