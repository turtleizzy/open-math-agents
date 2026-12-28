import Dec28SALimits

/-! The two ways in which the seed and its integral inner parameter could escape a finite box. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology

variable {n : ℤ} {l l' : Filter (Point n)} {x : ℝ}

structure Escape (l : Filter (Point n)) (x : ℝ) : Prop where
  hn : 1 < |n|
  mode : (x = 0 ∧ Tendsto Point.K l atTop) ∨
    ∃ v : Point n, x = v.X ∧ (∀ᶠ w in l, w.k = v.k) ∧ Tendsto (fun w => |(w.m:ℝ)|) l atTop

namespace Escape

variable (e : Escape l x)

theorem mono (h : l' ≤ l) (e : Escape l x) : Escape l' x := by
  refine ⟨e.hn,?_⟩
  rcases e.mode with ⟨ex,k⟩ | ⟨v,ex,hv,m⟩
  · exact Or.inl ⟨ex,k.mono_left h⟩
  exact Or.inr ⟨v,ex,hv.filter_mono h,m.mono_left h⟩

theorem fixed {v : Point n} (h : ∀ᶠ w in l, w.k = v.k) :
    Tendsto Point.K l (𝓝 v.K) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with w hw
  unfold Point.K
  rw [hw]

theorem K_inv_bdd (l : Filter (Point n)) : Bdd l (fun w => w.K⁻¹) := by
  refine ⟨1,Eventually.of_forall fun w => ?_⟩
  rw [abs_of_pos (inv_pos.mpr w.K_pos),← one_div,div_le_iff₀ w.K_pos,one_mul]
  exact w.K_ge

theorem S_inv_bdd (l : Filter (Point n)) : Bdd l (fun w => w.S⁻¹) :=
  ⟨1,Eventually.of_forall fun w => w.S_grid.inv_bound (by norm_num)⟩

theorem W_inv_bdd (l : Filter (Point n)) : Bdd l (fun w => w.W⁻¹) :=
  ⟨1,Eventually.of_forall fun w => w.W_grid.inv_bound (by norm_num)⟩

theorem gap_inv_bdd (l : Filter (Point n)) : Bdd l (fun w => w.gap⁻¹) :=
  ⟨1536,Eventually.of_forall fun w => w.gap_grid.inv_bound (by norm_num)⟩

include e

theorem small : |x| < 1/1000 := by
  rcases e.mode with ⟨rfl,_⟩ | ⟨v,rfl,_⟩
  · norm_num
  exact v.small

theorem good : Good x := good_of_small e.small

theorem X_lim : Tendsto Point.X l (𝓝 x) := by
  rcases e.mode with ⟨rfl,hk⟩ | ⟨v,rfl,hk,_⟩
  · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hk)
  exact tendsto_const_nhds.div ((fixed hk).pow 3) (pow_ne_zero 3 v.K_ne)

theorem growth_bdd : Bdd l (fun w => w.K^3/w.t^2) := by
  refine ⟨Point.growthConst n,Eventually.of_forall fun w => ?_⟩
  rw [abs_of_pos (div_pos (pow_pos w.K_pos 3) (sq_pos_of_ne_zero w.t_ne)),
    div_le_iff₀ (sq_pos_of_ne_zero w.t_ne)]
  exact w.growth e.hn

theorem k2_lim : Tendsto (fun w => w.K^2/w.t^2) l (𝓝 0) := by
  rcases e.mode with ⟨_,hk⟩ | ⟨v,_,hk,hm⟩
  · refine (e.growth_bdd.zero_mul hk.inv_tendsto_atTop).congr' ?_
    filter_upwards with w
    simp only [Pi.inv_apply]
    field_simp [w.K_ne]
  have hg : Tendsto (fun w : Point n => w.K^2*(scaleTwo n:ℝ)^10) l
      (𝓝 (v.K^2*(scaleTwo n:ℝ)^10)) := ((fixed hk).pow 2).mul_const _
  refine (hg.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hm)).congr' ?_
  filter_upwards with w
  simp only [Function.comp_apply,sq_abs,w.m_eq]
  field_simp [scale_ne (K:=ℝ) n]

theorem k1_lim : Tendsto (fun w => w.K/w.t^2) l (𝓝 0) := by
  refine ((K_inv_bdd l).zero_mul e.k2_lim).congr' ?_
  filter_upwards with w
  field_simp [w.K_ne]

theorem t_inv_lim : Tendsto (fun w => w.t⁻¹) l (𝓝 0) := by
  have ht : Tendsto (fun w => (w.t⁻¹)^2) l (𝓝 0) := by
    refine ((K_inv_bdd l).zero_mul e.k1_lim).congr' ?_
    filter_upwards with w
    field_simp [w.K_ne]
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using ht.sqrt

theorem k3τ_lim : Tendsto (fun w => w.K^3/w.τ) l (𝓝 0) := by
  refine (((K_inv_bdd l).pow 7).zero_mul e.t_inv_lim).congr' ?_
  filter_upwards with w
  unfold Point.τ
  field_simp [w.K_ne]

theorem y_scale_lim {r : ℕ} (hr : r ≤ 21) : Tendsto (fun w => w.K^r*w.y) l (𝓝 0) := by
  have h : Tendsto (fun w => w.K^21*w.y) l (𝓝 0) := by
    refine e.k1_lim.congr' ?_
    filter_upwards with w
    unfold Point.y Point.τ
    field_simp [w.K_ne]
  exact tendsto_const_nhds.squeeze h
    (fun w => (mul_pos (pow_pos w.K_pos _) w.y_pos).le)
    (fun w => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.K_ge hr) w.y_pos.le)

theorem y_lim : Tendsto Point.y l (𝓝 0) := by
  simpa using e.y_scale_lim (by decide : 0 ≤ 21)

theorem y_sq_lim : Tendsto (fun w => w.K^45*w.y^2) l (𝓝 0) := by
  refine (e.growth_bdd.zero_mul e.k2_lim).congr' ?_
  filter_upwards with w
  unfold Point.y Point.τ
  field_simp [w.K_ne]

#print axioms X_lim
#print axioms k2_lim
#print axioms k3τ_lim
#print axioms y_scale_lim
#print axioms y_sq_lim

end Escape
end ThreeCubesResearch.CubicBalance.SkewAlgebra
