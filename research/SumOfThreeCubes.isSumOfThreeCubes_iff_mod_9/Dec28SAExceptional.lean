import Dec28SAPhase

/-! The exceptional line cannot persist, either with moving k or with fixed k. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology

variable {n : ℤ} {l : Filter (Point n)} {x : ℝ}

theorem Point.exceptional_ratio (w : Point n) (hz : w.shift = 0)
    (hi : iHead w.X w.y ≠ 0) (hq : q w.X+w.y*w.β ≠ 0) :
    w.S^3/w.K^3 = -w.χ/(q w.X+w.y*w.β) := by
  rw [w.shift_eq hi] at hz
  field_simp [w.S_ne,w.τ_ne,w.K_ne,hq] at hz ⊢
  linear_combination hz

namespace Escape

variable (e : Escape l x) (hz : ∀ᶠ w in l, w.shift = 0)
include e hz

theorem exceptional_ratio :
    ∀ᶠ w in l, w.S^3/w.K^3 = -w.χ/(q w.X+w.y*w.β) := by
  filter_upwards [hz,e.iHead_ne,e.first_lim.eventually_ne e.good.q_ne] with w he hi hq
  exact w.exceptional_ratio he hi hq

theorem exceptional_lim : Tendsto (fun w => w.S^3/w.K^3) l (𝓝 (exceptional x)) := by
  rw [← e.good.chi_eq]
  refine (e.χ_lim.neg.div e.first_lim e.good.q_ne).congr' ?_
  exact (e.exceptional_ratio hz).mono fun _ he => he.symm

theorem exceptional_phase : Jet l Point.y Point.phase (fun w => p w.X) (p x) 0 := by
  refine ⟨e.phase_lim,e.p_lim,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hz] with w he
  unfold Point.shift at he
  unfold Point.phase
  rw [sub_eq_zero.mp he]
  field_simp [w.τ_ne,w.S_ne]
  ring

theorem exceptional_bound : Bdd l (fun w => (w.S^3/w.K^3 - exceptional w.X)/w.y) := by
  have h₃ : Tendsto (fun _ : Point n => (3:ℝ)) l (𝓝 3) := tendsto_const_nhds
  have ha := (Jet.same (y:=Point.y) e.alpha_lim).mul (e.mass_jet (e.exceptional_phase hz))
  have hb := (Jet.same (y:=Point.y) h₃).mul e.i_jet
  have hχ := ha.div hb (mul_ne_zero (by norm_num) e.good.iLead_ne)
  have j := hχ.div e.first_jet e.good.q_ne
  obtain ⟨B,hB⟩ := Bdd.of_limit j.diff.neg
  refine ⟨B,?_⟩
  filter_upwards [hB,e.exceptional_ratio hz] with w h he
  rw [he,← w.good.chi_eq]
  unfold Point.χ chiLead
  rw [show (- (alpha w.X*w.mass/(3*iHead w.X w.y))/(q w.X+w.y*w.β) -
      - (alpha w.X*massLead w.X/(3*iLead w.X))/q w.X)/w.y =
    -((alpha w.X*w.mass/(3*iHead w.X w.y)/(q w.X+w.y*w.β) -
      alpha w.X*massLead w.X/(3*iLead w.X)/q w.X)/w.y) by ring]
  exact h

theorem exceptional_fixed [l.NeBot] {v : Point n} (ex : x = v.X)
    (hk : ∀ᶠ w in l, w.k = v.k) : False := by
  subst x
  have lim : Tendsto (fun w => w.S^3) l (𝓝 (v.K^3*exceptional v.X)) := by
    refine (((fixed hk).pow 3).mul (e.exceptional_lim hz)).congr' ?_
    filter_upwards with w
    field_simp [w.K_ne]
  obtain ⟨m,hm⟩ := integer_limit lim (fun w => by
    refine ⟨(ResidualTransfer.ell w.M)^3,?_⟩
    simp [Point.S])
  exact v.exceptional_nonintegral m hm

theorem exceptional_scaled (ex : x = 0) :
    Tendsto (fun w => w.K^3*(w.S^3 - (-27*w.K^3/80 - 8397*(n:ℝ)/400))) l
      (𝓝 (-958581*(n:ℝ)^2/1000)) := by
  subst x
  have h₁ := (e.exceptional_bound hz).zero_mul (e.y_scale_lim (by decide : 6 ≤ 21))
  have h₂ := (((e.X_lim.const_mul (27*(n:ℝ)^2)).mul e.tail_lim).div
    (((e.b_lim.pow 3).const_mul 2000).mul e.F_lim)
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 e.good.hb)) e.good.hF))
  have h := (h₁.sub h₂).add
    (tendsto_const_nhds (x:=(-958581*(n:ℝ)^2/1000)))
  rw [mul_zero,zero_mul,zero_div,sub_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards with w
  simp only [Pi.div_apply,w.good.exceptional_series,w.X_eq]
  field_simp [w.K_ne,w.good.hb,w.good.hF,w.y_pos.ne']
  ring

theorem exceptional_large [l.NeBot] (ex : x = 0) (hk : Tendsto Point.K l atTop) : False := by
  have h := e.exceptional_scaled hz ex
  have hn : (n:ℝ) ≠ 0 := by
    have hn := e.hn
    exact_mod_cast (show n ≠ 0 by intro h; simp [h] at hn)
  have ne := h.eventually_ne (by positivity : -958581*(n:ℝ)^2/1000 ≠ 0)
  have h₀ : Tendsto (fun w => w.S^3 - (-27*w.K^3/80 - 8397*(n:ℝ)/400)) l (𝓝 0) := by
    refine (h.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hk)).congr' ?_
    filter_upwards with w
    simp only [Function.comp_apply,mul_div_cancel_left₀ _ (pow_ne_zero 3 w.K_ne)]
  have he := Grid.eventually_zero (by norm_num : (0:ℝ)<400)
    (fun w => w.exceptional_grid (ResidualTransfer.ell w.M)) h₀
  obtain ⟨w,hz,hn⟩ := (he.and ne).exists
  exact hn (by rw [hz,mul_zero])

omit hz in
theorem shift_ne : ∀ᶠ w in l, w.shift ≠ 0 := by
  by_contra he
  have hf : ∃ᶠ w in l, w.shift = 0 := he
  let l' := l ⊓ 𝓟 {w | w.shift = 0}
  have : l'.NeBot := frequently_iff_neBot.mp hf
  have ez : ∀ᶠ w in l', w.shift = 0 :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have el := e.mono (show l' ≤ l from inf_le_left)
  rcases el.mode with ⟨ex,hk⟩ | ⟨v,ex,hk,_⟩
  · exact el.exceptional_large ez ex hk
  exact el.exceptional_fixed ez ex hk

#print axioms exceptional_bound
#print axioms exceptional_fixed
#print axioms exceptional_scaled
#print axioms exceptional_large
#print axioms shift_ne

end Escape
end ThreeCubesResearch.CubicBalance.SkewAlgebra
