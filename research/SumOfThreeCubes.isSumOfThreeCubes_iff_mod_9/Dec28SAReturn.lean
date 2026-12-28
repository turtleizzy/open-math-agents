import Dec28SAExceptional

/-! The second cancellation converges, and its error times k^15 tends to zero. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology

variable {n : ℤ} {l : Filter (Point n)} {x : ℝ}

namespace Escape

variable (e : Escape l x)

theorem shift_inv_bdd (l : Filter (Point n)) : Bdd l (fun w => w.shift⁻¹) :=
  ⟨96,Eventually.of_forall fun w => w.shift_grid.inv_bound (by norm_num)⟩

include e

theorem τ_ratio_bdd : Bdd l (fun w => w.τ/w.S) := by
  let u := fun w : Point n => w.K^3/(w.τ*w.S^2)*w.χ
  have hu : Tendsto u l (𝓝 0) := by
    have b := ((S_inv_bdd l).pow 2).mul (Bdd.of_limit e.χ_lim)
    refine (b.zero_mul e.k3τ_lim).congr' ?_
    filter_upwards with w
    unfold u
    ring
  have h : Tendsto (fun w => 1-u w*w.shift⁻¹) l (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub ((shift_inv_bdd l).zero_mul hu)
  have b := ((Bdd.of_limit e.first_lim).mul (shift_inv_bdd l)).mul
    (Bdd.of_limit (h.inv₀ one_ne_zero))
  obtain ⟨C,hC⟩ := b
  refine ⟨C,?_⟩
  filter_upwards [e.iHead_ne,e.shift_ne,h.eventually_ne one_ne_zero,hC] with w hi hz hd hc
  have he : w.τ/w.S =
      ((q w.X+w.y*w.β)*w.shift⁻¹)*(1-u w*w.shift⁻¹)⁻¹ := by
    rw [← div_eq_mul_inv _ (1-u w*w.shift⁻¹),eq_div_iff hd]
    have hq : w.shift = w.S/w.τ*(q w.X+w.y*w.β) + u w := w.shift_eq hi
    field_simp [w.τ_ne,w.S_ne,hz] at hq ⊢
    linear_combination hq
  rw [he]
  exact hc

theorem R_lim : Tendsto Point.R l (𝓝 (c x)) := by
  have b := (e.τ_ratio_bdd.pow 3).mul (Bdd.of_limit e.χ_lim)
  have h := e.β_lim.add (b.zero_mul e.k3τ_lim)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [e.iHead_ne] with w hi
  rw [w.R_eq hi]
  ring

theorem R_ne : ∀ᶠ w in l, w.R ≠ 0 := e.R_lim.eventually_ne e.good.c_ne

theorem W_ne : ∀ᶠ w in l, w.W ≠ 0 := by
  filter_upwards [e.R_ne] with w h
  intro hz
  exact h (by simp [Point.R,hz])

theorem R_error_bdd : Bdd l (fun w => (L w.X*w.R)^3*w.χ) :=
  Bdd.of_limit (((e.L_lim.mul e.R_lim).pow 3).mul e.χ_lim)

theorem R_small : Tendsto (fun w => w.K^15*(w.R-c w.X)) l (𝓝 0) := by
  have h₁ := (Bdd.of_limit e.β_jet.diff).zero_mul (e.y_scale_lim (by decide : 15 ≤ 21))
  have h₂ := (((W_inv_bdd l).pow 3).mul e.R_error_bdd).zero_mul e.y_sq_lim
  have h := h₁.add h₂
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [e.W_ne,e.iHead_ne] with w hw hi
  have hR := w.R_refined hi hw
  field_simp [w.y_pos.ne',hw] at hR ⊢
  linear_combination -w.K^15 * hR

theorem pade_small :
    Tendsto (fun w => w.K^15*(w.shift/(w.W*w.t*w.K)-Z w.X)) l (𝓝 0) := by
  have hx := e.good.c_ne
  have h := ((((e.y_scale_lim (by decide : 15 ≤ 21)).mul e.R_lim).mul e.c_lim).sub
    (e.q_lim.mul e.R_small)).div ((e.L_lim.mul e.R_lim).mul e.c_lim)
      (mul_ne_zero (mul_ne_zero e.good.L_ne hx) hx)
  rw [zero_mul,zero_mul,mul_zero,sub_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [e.R_ne,e.W_ne] with w hr hw
  have hq : w.shift/(w.W*w.t*w.K) = (q w.X+w.y*w.R)/(L w.X*w.R) := by
    rw [w.shift_R]
    have hw' : w.W = w.R*(w.K^9*L w.X*w.S)/w.τ^2 := by
      unfold Point.R
      field_simp [w.τ_ne,w.K_ne,w.good.L_ne,w.S_ne]
    rw [hw']
    unfold Point.τ
    field_simp [w.K_ne,w.t_ne,w.S_ne,w.good.L_ne,hr]
  rw [hq]
  simp only [Pi.div_apply,Z]
  field_simp [w.good.L_ne,w.good.c_ne,hr]
  ring

#print axioms τ_ratio_bdd
#print axioms R_lim
#print axioms W_ne
#print axioms R_small
#print axioms pade_small

end Escape
end ThreeCubesResearch.CubicBalance.SkewAlgebra
