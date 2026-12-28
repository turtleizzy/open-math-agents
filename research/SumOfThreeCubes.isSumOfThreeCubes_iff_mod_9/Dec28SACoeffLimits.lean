import Dec28SAEscape

/-! Limits of the polynomial and rational coefficient functions. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology

noncomputable section

def massLead (x : ℝ) := 4*g₀ x/(3*p x ^ 2)
def chiLead (x : ℝ) := alpha x*massLead x/(3*iLead x)

theorem Good.chi_eq {x : ℝ} (hx : Good x) :
    -chiLead x/q x = exceptional x := by
  unfold chiLead massLead exceptional iLead H₀ I₂
  field_simp [hx.alpha_ne,hx.p_ne,hx.q_ne,hx.ha,hx.hu]
  ring

namespace Escape

variable {n : ℤ} {l : Filter (Point n)} {x : ℝ} (e : Escape l x)
include e

theorem a_lim : Tendsto (fun w => a w.X) l (𝓝 (a x)) := by
  have h : Continuous (a : ℝ → ℝ) := by unfold a; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem b_lim : Tendsto (fun w => b w.X) l (𝓝 (b x)) := by
  have h : Continuous (b : ℝ → ℝ) := by unfold b; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem u_lim : Tendsto (fun w => u w.X) l (𝓝 (u x)) := by
  have h : Continuous (u : ℝ → ℝ) := by unfold u; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem v_lim : Tendsto (fun w => v w.X) l (𝓝 (v x)) := by
  have h : Continuous (v : ℝ → ℝ) := by unfold v; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem alpha_lim : Tendsto (fun w => alpha w.X) l (𝓝 (alpha x)) := by
  have h : Continuous (alpha : ℝ → ℝ) := by unfold alpha u v; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem delta_lim : Tendsto (fun w => delta w.X) l (𝓝 (delta x)) := by
  have h : Continuous (delta : ℝ → ℝ) := by unfold delta b; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem omega_lim : Tendsto (fun w => omega w.X) l (𝓝 (omega x)) := by
  have h : Continuous (omega : ℝ → ℝ) := by unfold omega a delta b; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem F_lim : Tendsto (fun w => F w.X) l (𝓝 (F x)) := by
  have h : Continuous (F : ℝ → ℝ) := by unfold F; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem L_lim : Tendsto (fun w => L w.X) l (𝓝 (L x)) := by
  have h : Continuous (L : ℝ → ℝ) := by unfold L u v; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem phi_lim : Tendsto (fun w => phi w.X) l (𝓝 (phi x)) := by
  have h : Continuous (phi : ℝ → ℝ) := by unfold phi; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem h_lim : Tendsto (fun w => h w.X) l (𝓝 (h x)) := by
  have h : Continuous (h : ℝ → ℝ) := by unfold h; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem iLead_lim : Tendsto (fun w => iLead w.X) l (𝓝 (iLead x)) := by
  have h : Continuous (iLead : ℝ → ℝ) := by unfold iLead alpha I₂ u v a; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem I₀_lim : Tendsto (fun w => I₀ w.X) l (𝓝 (I₀ x)) := by
  have h : Continuous (I₀ : ℝ → ℝ) := by unfold I₀ alpha u v; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem I₁_lim : Tendsto (fun w => I₁ w.X) l (𝓝 (I₁ x)) := by
  have h : Continuous (I₁ : ℝ → ℝ) := by unfold I₁ u; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem G₀_lim : Tendsto (fun w => G₀ w.X) l (𝓝 (G₀ x)) := by
  have h : Continuous (G₀ : ℝ → ℝ) := by unfold G₀ alpha u v omega a delta b; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem G₁_lim : Tendsto (fun w => G₁ w.X) l (𝓝 (G₁ x)) := by
  have h : Continuous (G₁ : ℝ → ℝ) := by unfold G₁ omega a delta b; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem p_lim : Tendsto (fun w => p w.X) l (𝓝 (p x)) := by
  have h : Continuous (p : ℝ → ℝ) := by unfold p a v; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem padeB_lim : Tendsto (fun w => padeB w.X) l (𝓝 (padeB x)) := by
  have h : Continuous (padeB : ℝ → ℝ) := by unfold padeB; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem padeA_lim : Tendsto (fun w => padeA w.X) l (𝓝 (padeA x)) := by
  have h : Continuous (padeA : ℝ → ℝ) := by unfold padeA; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem tail_lim : Tendsto (fun w => tail w.X) l (𝓝 (tail x)) := by
  have h : Continuous (tail : ℝ → ℝ) := by unfold tail; fun_prop
  exact (h.tendsto x).comp e.X_lim

theorem q_lim : Tendsto (fun w => q w.X) l (𝓝 (q x)) :=
  e.F_lim.neg.div e.L_lim e.good.L_ne

theorem c_lim : Tendsto (fun w => c w.X) l (𝓝 (c x)) := by
  have ha := e.good.ha
  have hu := e.good.hu
  have hv := e.good.hv
  exact (((e.b_lim.pow 2).const_mul 16).mul e.h_lim).div
    (((e.a_lim.const_mul 243).mul (e.u_lim.pow 4)).mul (e.v_lim.pow 2)) (by positivity)

theorem f_lim : Tendsto (fun w => f w.X) l (𝓝 (f x)) := by
  have ha := e.good.ha
  have hu := e.good.hu
  have hv := e.good.hv
  exact (((e.b_lim.pow 2).const_mul (-8)).mul e.phi_lim).div
    ((((e.a_lim.pow 3).const_mul 2187).mul (e.u_lim.pow 6)).mul (e.v_lim.pow 3)) (by positivity)

theorem gamma_lim : Tendsto (fun w => gamma w.X) l (𝓝 (gamma x)) :=
  e.omega_lim.div ((e.a_lim.pow 2).mul (e.alpha_lim.pow 2))
    (mul_ne_zero (pow_ne_zero _ e.good.ha) (pow_ne_zero _ e.good.alpha_ne))

theorem g₀_lim : Tendsto (fun w => g₀ w.X) l (𝓝 (g₀ x)) :=
  (((e.a_lim.pow 6).const_mul 27).mul (e.alpha_lim.pow 4)).div (e.delta_lim.pow 3)
    (pow_ne_zero _ e.good.delta_ne)

theorem gTail_lim : Tendsto (fun w => gTail w.X w.y) l (𝓝 (g₀ x*gamma x)) := by
  have hd := pow_ne_zero 3 e.good.delta_ne
  have hg₀ := e.G₀_lim.div ((e.alpha_lim.pow 2).mul (e.delta_lim.pow 3))
    (mul_ne_zero (pow_ne_zero _ e.good.alpha_ne) hd)
  have hg₁ := e.G₁_lim.div (e.delta_lim.pow 3) hd
  simpa only [gTail,Pi.div_apply,zero_mul,add_zero] using
    (e.g₀_lim.mul e.gamma_lim).add (e.y_lim.mul (hg₁.add (e.y_lim.mul hg₀)))

theorem gHead_lim : Tendsto (fun w => gHead w.X w.y) l (𝓝 (g₀ x)) := by
  simpa only [gHead,zero_mul,add_zero] using e.g₀_lim.add (e.y_lim.mul e.gTail_lim)

theorem iTail_lim : Tendsto (fun w => iTail w.X w.y) l (𝓝 (alpha x ^ 2*I₁ x)) := by
  simpa only [iTail,zero_mul,add_zero] using
    ((e.alpha_lim.pow 2).mul e.I₁_lim).add (e.y_lim.mul e.I₀_lim)

theorem iHead_lim : Tendsto (fun w => iHead w.X w.y) l (𝓝 (iLead x)) := by
  simpa only [iHead,zero_mul,add_zero] using e.iLead_lim.add (e.y_lim.mul e.iTail_lim)

theorem iHead_ne : ∀ᶠ w in l, iHead w.X w.y ≠ 0 :=
  e.iHead_lim.eventually_ne e.good.iLead_ne

theorem jHead_lim : Tendsto (fun w => jHead w.X w.y) l (𝓝 (c x*iLead x)) := by
  simpa only [jHead,zero_mul,add_zero] using (e.c_lim.mul e.iLead_lim).add (e.y_lim.mul
    (((e.c_lim.mul (e.alpha_lim.pow 2)).mul e.I₁_lim).add (e.f_lim.mul e.iLead_lim)))

theorem β_lim : Tendsto Point.β l (𝓝 (c x)) := by
  have h := e.jHead_lim.div e.iHead_lim e.good.iLead_ne
  rw [mul_div_cancel_right₀ _ e.good.iLead_ne] at h
  exact h

theorem β_jet : Jet l Point.y Point.β (fun w => c w.X) (c x) (f x) := by
  refine ⟨e.β_lim,e.c_lim,?_⟩
  have h := ((e.f_lim.mul e.iLead_lim).sub
    ((e.y_lim.mul e.c_lim).mul e.I₀_lim)).div e.iHead_lim e.good.iLead_ne
  rw [zero_mul,zero_mul,sub_zero,mul_div_cancel_right₀ _ e.good.iLead_ne] at h
  refine h.congr' ?_
  filter_upwards [e.iHead_ne] with w hi
  simp only [Pi.div_apply,Point.β]
  rw [div_sub' hi,mul_comm (iHead w.X w.y) (c w.X),jHead_diff]
  field_simp [w.y_pos.ne',hi]

#print axioms gHead_lim
#print axioms iHead_lim
#print axioms jHead_lim
#print axioms β_jet
#print axioms Good.chi_eq

end Escape
end
end ThreeCubesResearch.CubicBalance.SkewAlgebra
