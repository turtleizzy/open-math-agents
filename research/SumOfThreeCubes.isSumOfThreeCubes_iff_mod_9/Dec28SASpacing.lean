import Dec28SAReturn

/-!
The scaled Padé error has a nonzero limit. Its integer denominator supplies
the extra saving in the first variation of the second cancellation.
-/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open Filter Topology

noncomputable section

variable {n : ℤ} {l : Filter (Point n)} {x : ℝ}

def padeValue (n : ℤ) (x : ℝ) := 729*(n:ℝ)^5*(11632*x-50287)/(2*b x ^ 2*h x)

theorem Point.gap_eq (w : Point n) (hw : w.W ≠ 0) :
    w.K^8*w.gap/(w.W*w.t) =
      padeB w.X*(w.K^15*(w.shift/(w.W*w.t*w.K)-SkewAlgebra.Z w.X)) + padeValue n w.X := by
  have h : padeValue n w.X = w.K^15*(padeB w.X*SkewAlgebra.Z w.X-padeA w.X) := by
    unfold padeValue
    rw [w.good.pade,w.X_eq]
    ring
  rw [h]
  unfold Point.gap
  field_simp [w.K_ne,w.t_ne,hw]
  ring

namespace Escape

variable (e : Escape l x)
include e

theorem gap_lim : Tendsto (fun w => w.K^8*w.gap/(w.W*w.t)) l (𝓝 (padeValue n x)) := by
  have hp : Tendsto (fun w => padeValue n w.X) l (𝓝 (padeValue n x)) :=
    (((e.X_lim.const_mul 11632).sub (tendsto_const_nhds (x:=50287))).const_mul
      (729*(n:ℝ)^5)).div (((e.b_lim.pow 2).const_mul 2).mul e.h_lim)
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ e.good.hb)) e.good.hh)
  have h := (e.padeB_lim.mul e.pade_small).add hp
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  exact e.W_ne.mono fun w hw => (w.gap_eq hw).symm

theorem gap_ne : ∀ᶠ w in l, w.gap ≠ 0 := by
  have hn : (n:ℝ) ≠ 0 := by
    have hn := e.hn
    exact_mod_cast (show n ≠ 0 by intro h; simp [h] at hn)
  have h₁ : 11632*x - 50287 ≠ 0 := ne_of_lt (by linarith [(abs_lt.mp e.small).2])
  have h : padeValue n x ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) h₁)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ e.good.hb)) e.good.hh)
  filter_upwards [e.gap_lim.eventually_ne h] with w he
  exact fun hz => he (by rw [hz,mul_zero,zero_div])

theorem correction_lim : Tendsto (fun w => w.K^30*w.y/w.W^3) l (𝓝 0) := by
  rcases e.mode with ⟨_,hk⟩ | ⟨v,_,hk,_⟩
  · have b := (((Bdd.of_limit e.gap_lim).pow 2).mul ((gap_inv_bdd l).pow 2)).mul (W_inv_bdd l)
    have h : Tendsto (fun w => (w.K⁻¹)^6) l (𝓝 0) := by
      simpa using hk.inv_tendsto_atTop.pow 6
    refine (b.zero_mul h).congr' ?_
    filter_upwards [e.gap_ne,e.W_ne] with w hg hw
    unfold Point.y Point.τ
    field_simp [w.K_ne,hg,hw,w.t_ne]
  have b := (Bdd.of_limit ((fixed hk).pow 30)).mul ((W_inv_bdd l).pow 3)
  refine (b.zero_mul e.y_lim).congr' ?_
  filter_upwards with w
  ring

theorem R_jet : Jet l Point.y Point.R (fun w => c w.X) (c x) (f x) := by
  refine ⟨e.R_lim,e.c_lim,?_⟩
  have h := e.β_jet.diff.add (e.R_error_bdd.zero_mul e.correction_lim)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [e.W_ne,e.iHead_ne] with w hw hi
  have hr := w.R_refined hi hw
  field_simp [hw,w.y_pos.ne'] at hr ⊢
  linear_combination -hr

theorem phase_jet : Jet l Point.y Point.phase (fun w => p w.X) (p x) (q x) := by
  refine ⟨e.phase_lim,e.p_lim,?_⟩
  have h := e.q_lim.add (e.y_lim.mul e.R_lim)
  rw [zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards with w
  rw [w.phase_R,add_sub_cancel_left,mul_div_cancel_left₀ _ w.y_pos.ne']

#print axioms gap_lim
#print axioms gap_ne
#print axioms correction_lim
#print axioms R_jet
#print axioms phase_jet

end Escape
end
end ThreeCubesResearch.CubicBalance.SkewAlgebra
