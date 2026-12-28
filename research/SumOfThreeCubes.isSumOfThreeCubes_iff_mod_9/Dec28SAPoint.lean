import Dec28SASecond
import Dec28SASeed
import Dec28SkewGrowth

/-! Closed rows with integral normalized inner parameter m. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

/-- The multiplier is unrestricted. No marked congruences are imposed. -/
structure Point (n : ℤ) where
  k : ℤ
  m : ℤ
  C : ℤ
  D : ℤ
  Y : ℤ
  d : ℤ
  U : Vec ℤ
  M : Eis
  V : Eis
  seed : Normalized n k C D U
  row : Row n C D (A n C D*m) Y d M V U
  closed : d = ell (M*V)

noncomputable section
namespace Point

variable {n : ℤ} (w : Point n)

def K := (w.k : ℝ)
def X := (n : ℝ)/w.K^3
def t := inner ℝ n w.m
def τ := w.K^10*w.t
def S := (ell w.M : ℝ)
def Z := (diff w.M : ℝ)
def y := 1/w.τ^2
def phase := w.Z/(w.τ*w.S)
def width := 3*w.phase^2+w.y
def mass := (w.d:ℝ)*w.S^2/(w.K^3*w.τ^4)
def shift := w.Z-p w.X*w.τ*w.S
def W := w.K^9*(L w.X*w.τ*w.shift+F w.X*w.S)
def R := w.τ^2*w.W/(w.K^9*L w.X*w.S)
def gap := w.K^6*padeB w.X*w.shift - w.K^7*padeA w.X*w.W*w.t
def defect := (w.d:ℝ)*w.W^2 - w.K^21*P₀ w.X
def β := jHead w.X w.y/iHead w.X w.y
def χ := alpha w.X*w.mass/(3*iHead w.X w.y)

theorem frame : Frame n w.k w.C w.D (scaleTwo n ^ 2) := w.seed.chart

theorem data : Data n w.C w.D w.U := w.seed.data

theorem k_pos : 0 < w.k := seed_pos w.seed

theorem K_ge : 1 ≤ w.K := by
  unfold K
  exact_mod_cast (show 1 ≤ w.k from w.k_pos)

theorem K_pos : 0 < w.K := zero_lt_one.trans_le w.K_ge
theorem K_ne : w.K ≠ 0 := w.K_pos.ne'

theorem X_eq : (n : ℝ) = w.K^3*w.X := by
  unfold X
  field_simp [w.K_ne]

theorem small : |w.X| < 1/1000 := by
  unfold X K
  exact small_ratio (by exact_mod_cast w.frame.big)

theorem good : Good w.X := good_of_small w.small

theorem skew : 0 < (ell w.M*w.m)^2 ∧ w.C^4*(ell w.M*w.m)^2 ≤ 313600*w.M.norm :=
  w.row.skew_inner w.data w.frame w.closed

theorem S_ne : w.S ≠ 0 := by
  have h : ell w.M ≠ 0 := by
    intro hz
    have := w.skew.1
    simp [hz] at this
  unfold S
  exact_mod_cast h

theorem m_ne : w.m ≠ 0 := by
  intro hz
  have := w.skew.1
  simp [hz] at this

theorem t_ne : w.t ≠ 0 :=
  div_ne_zero (by exact_mod_cast w.m_ne) (pow_ne_zero _ (scale_ne n))

theorem τ_ne : w.τ ≠ 0 := mul_ne_zero (pow_ne_zero _ w.K_ne) w.t_ne

theorem y_pos : 0 < w.y := one_div_pos.mpr (sq_pos_of_ne_zero w.τ_ne)

theorem width_pos : 0 < w.width :=
  add_pos_of_nonneg_of_pos (by positivity) w.y_pos

theorem equations : Equations w.K w.X w.τ w.S w.Z (w.d:ℝ) := by
  exact seed_equations w.seed w.row w.closed

theorem norm_eq : w.width*w.mass = 4*gHead w.X w.y :=
  w.equations.reversed_norm w.good w.τ_ne w.S_ne w.K_ne

theorem mass_eq : w.mass = 4*gHead w.X w.y/w.width := by
  rw [← w.norm_eq,mul_div_cancel_left₀ _ w.width_pos.ne']

theorem trace_eq : 3*iHead w.X w.y*(w.phase - p w.X - w.y*q w.X) =
    3*w.y^2*jHead w.X w.y + alpha w.X*(w.d:ℝ)/(w.S*w.τ^6) :=
  w.equations.reversed_trace w.good w.τ_ne w.S_ne

theorem phase_eq (hi : iHead w.X w.y ≠ 0) :
    w.phase = p w.X + w.y*(q w.X + w.y*w.β + w.K^3/w.S^3*w.χ) := by
  have h := w.trace_eq
  have hk := w.K_ne
  have ht := w.τ_ne
  have hs := w.S_ne
  unfold β χ mass y at *
  field_simp [hi,hk,ht,hs] at h ⊢
  linear_combination h

theorem shift_eq (hi : iHead w.X w.y ≠ 0) :
    w.shift = w.S/w.τ*(q w.X+w.y*w.β) + w.K^3/(w.τ*w.S^2)*w.χ := by
  have h := w.phase_eq hi
  unfold phase y at h
  unfold shift y
  field_simp [w.S_ne,w.τ_ne] at h ⊢
  linear_combination h

theorem R_eq (hi : iHead w.X w.y ≠ 0) :
    w.R = w.β + w.K^3/w.τ*(w.τ/w.S)^3*w.χ := by
  unfold R W
  rw [w.shift_eq hi]
  unfold y q
  field_simp [w.S_ne,w.τ_ne,w.K_ne,w.good.L_ne]
  ring

theorem shift_R :
    w.shift = w.S/w.τ*(q w.X + w.y*w.R) := by
  unfold R W y q
  field_simp [w.S_ne,w.τ_ne,w.K_ne,w.good.L_ne]
  ring

theorem phase_R :
    w.phase = p w.X + w.y*(q w.X + w.y*w.R) := by
  have he := w.shift_R
  unfold shift y at he
  unfold phase y
  field_simp [w.S_ne,w.τ_ne] at he ⊢
  linear_combination he

theorem R_refined (hi : iHead w.X w.y ≠ 0) (hw : w.W ≠ 0) :
    w.R = w.β + (w.K^30*w.y^2/w.W^3)*(L w.X*w.R)^3*w.χ := by
  refine (w.R_eq hi).trans ?_
  unfold R y
  field_simp [w.S_ne,w.τ_ne,w.K_ne,w.good.L_ne,hw]

theorem mass_R :
    (w.d:ℝ)*w.W^2 = w.K^21*(w.mass*(L w.X*w.R)^2) := by
  unfold R mass
  field_simp [w.S_ne,w.τ_ne,w.K_ne,w.good.L_ne]

#print axioms equations
#print axioms norm_eq
#print axioms trace_eq
#print axioms phase_eq
#print axioms shift_eq
#print axioms R_eq
#print axioms shift_R
#print axioms phase_R
#print axioms R_refined
#print axioms mass_R

end Point
end
end ThreeCubesResearch.CubicBalance.SkewAlgebra
