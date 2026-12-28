import Dec28SACoeffLimits

/-! The first trace estimate and its improvement after the direction of the multiplier is known. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology

namespace Escape

variable {n : ℤ} {l : Filter (Point n)} {x : ℝ} (e : Escape l x)
include e

theorem χ_width_lim : Tendsto (fun w => w.χ*w.width) l
    (𝓝 (alpha x*(4*g₀ x)/(3*iLead x))) := by
  have h := (e.alpha_lim.mul (e.gHead_lim.const_mul 4)).div (e.iHead_lim.const_mul 3)
    (mul_ne_zero (by norm_num) e.good.iLead_ne)
  refine h.congr' ?_
  filter_upwards with w
  simp only [Pi.div_apply,Point.χ]
  rw [← w.norm_eq]
  ring

theorem phase_error : Tendsto (fun w => w.y*(w.K^3/w.S^3*w.χ)) l (𝓝 0) := by
  have hw : Bdd l (fun w => (w.K^4*w.width)⁻¹) :=
    ⟨1254400,Eventually.of_forall Point.width_inv_bound⟩
  have b := (hw.mul ((S_inv_bdd l).pow 3)).mul (Bdd.of_limit e.χ_width_lim)
  refine (b.zero_mul (e.y_scale_lim (by decide : 7 ≤ 21))).congr' ?_
  filter_upwards with w
  field_simp [w.width_pos.ne',w.K_ne,w.S_ne]

theorem phase_lim : Tendsto Point.phase l (𝓝 (p x)) := by
  have h := e.p_lim.add
    ((e.y_lim.mul (e.q_lim.add (e.y_lim.mul e.β_lim))).add e.phase_error)
  rw [zero_mul,zero_add,add_zero] at h
  refine h.congr' ?_
  filter_upwards [e.iHead_ne] with w hi
  rw [w.phase_eq hi]
  ring

theorem width_lim : Tendsto Point.width l (𝓝 (3*p x ^ 2)) := by
  have h := ((e.phase_lim.pow 2).const_mul 3).add e.y_lim
  rw [add_zero] at h
  exact h

theorem width_ne : (3*p x ^ 2) ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ e.good.p_ne)

theorem mass_lim : Tendsto Point.mass l (𝓝 (massLead x)) := by
  refine ((e.gHead_lim.const_mul 4).div e.width_lim e.width_ne).congr' ?_
  exact Eventually.of_forall fun w => w.mass_eq.symm

theorem χ_lim : Tendsto Point.χ l (𝓝 (chiLead x)) :=
  (e.alpha_lim.mul e.mass_lim).div (e.iHead_lim.const_mul 3)
    (mul_ne_zero (by norm_num) e.good.iLead_ne)

theorem first_lim : Tendsto (fun w => q w.X + w.y*w.β) l (𝓝 (q x)) := by
  have h := e.q_lim.add (e.y_lim.mul e.β_lim)
  rw [zero_mul,add_zero] at h
  exact h

theorem g_jet : Jet l Point.y (fun w => gHead w.X w.y)
    (fun w => g₀ w.X) (g₀ x) (g₀ x*gamma x) := by
  refine ⟨e.gHead_lim,e.g₀_lim,e.gTail_lim.congr' ?_⟩
  filter_upwards with w
  rw [gHead,add_sub_cancel_left,mul_div_cancel_left₀ _ w.y_pos.ne']

theorem i_jet : Jet l Point.y (fun w => iHead w.X w.y)
    (fun w => iLead w.X) (iLead x) (alpha x ^ 2*I₁ x) := by
  refine ⟨e.iHead_lim,e.iLead_lim,e.iTail_lim.congr' ?_⟩
  filter_upwards with w
  rw [iHead,add_sub_cancel_left,mul_div_cancel_left₀ _ w.y_pos.ne']

theorem first_jet : Jet l Point.y (fun w => q w.X + w.y*w.β)
    (fun w => q w.X) (q x) (c x) := by
  refine ⟨e.first_lim,e.q_lim,e.β_lim.congr' ?_⟩
  filter_upwards with w
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ w.y_pos.ne']

theorem width_jet {D : ℝ} (h : Jet l Point.y Point.phase (fun w => p w.X) (p x) D) :
    Jet l Point.y Point.width (fun w => 3*p w.X ^ 2) (3*p x ^ 2) (6*p x*D+1) := by
  refine ⟨e.width_lim,(e.p_lim.pow 2).const_mul 3,?_⟩
  have j := (h.sq.diff.const_mul 3).add (tendsto_const_nhds (x:=1))
  rw [show 3*(2*p x*D)+1 = 6*p x*D + 1 by ring] at j
  refine j.congr' ?_
  filter_upwards with w
  unfold Point.width
  field_simp [w.y_pos.ne']
  ring

theorem mass_jet {D : ℝ} (h : Jet l Point.y Point.phase (fun w => p w.X) (p x) D) :
    Jet l Point.y Point.mass (fun w => massLead w.X) (massLead x)
      (massLead x*(gamma x - 2*D/p x - 1/(3*p x ^ 2))) := by
  have hc : Tendsto (fun _ : Point n => (4:ℝ)) l (𝓝 4) := tendsto_const_nhds
  have h₄ := (Jet.same (y:=Point.y) hc).mul e.g_jet
  have j := h₄.div (e.width_jet h) e.width_ne
  have hm : (fun w : Point n => 4*gHead w.X w.y/w.width) = Point.mass :=
    funext fun w => w.mass_eq.symm
  rw [hm] at j
  have hd : ((0*g₀ x + 4*(g₀ x*gamma x))*(3*p x ^ 2)-4*g₀ x*(6*p x*D+1))/
      (3*p x ^ 2)^2 = massLead x*(gamma x - 2*D/p x - 1/(3*p x ^ 2)) := by
    unfold massLead
    field_simp [e.good.p_ne]
    ring
  rw [hd] at j
  exact j

#print axioms phase_lim
#print axioms mass_lim
#print axioms χ_lim
#print axioms mass_jet

end Escape
end ThreeCubesResearch.CubicBalance.SkewAlgebra
