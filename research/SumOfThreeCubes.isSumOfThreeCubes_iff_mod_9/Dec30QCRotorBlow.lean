import Dec30QCRotorExpand

/-! A small non-real character difference can be expanded to any circle target. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem Base.expand (P : Base) (hk : 0 < k) (he : 0 < ε) :
    ∃ N : ℕ, ∀ x : X, Law P x → x ≠ 0 → x (bottom N) = 0 →
      ∀ t : T, ∃ g : G, |P.w (k • g)| < ε ∧ dist (x (k • g)) t < ε := by
  choose j l hj hl hne using choices
  choose D hD using fun i => P.amplify_one hk he (hj i) (hl i) (hne i)
  refine ⟨Finset.univ.sup D, fun x hx hn h0 t => ?_⟩
  obtain ⟨i,d,hd,h1,h2⟩ := hx.first hn _ h0
  exact hD i d ((Finset.le_sup (f:=D) (Finset.mem_univ i)).trans_lt hd) x hx h1 h2 t

theorem sh_wave (P : Base) (a : G) (r : ℝ) :
    sh a (wave P r) = wave P (r * Real.exp (P.w a)) := by
  ext b
  simp only [wave, sh, map_add, Real.exp_add]
  congr 1
  ring

theorem wave_norm (P : Base) (r : ℝ) (a : G) :
    ‖wave P r a‖ ≤ |r| * Real.exp (P.w a) := by
  simpa [wave, abs_mul,abs_of_pos (Real.exp_pos _)] using
    circle_bound (r * Real.exp (P.w a))

theorem Base.amplify (P : Base) (hk : 0 < k) (he : 0 < ε) (a : G) :
    ∃ b : G, ∃ δ > (0:ℝ), ∀ x : X, Law P x → (∀ t, x ≠ wave P t) →
      ‖x b‖ < δ → ∀ t : T, ∃ g : G, |P.w (k • g)| < ε ∧
      dist (x (a + k • g)) t < ε := by
  obtain ⟨N,hN⟩ := P.expand hk (half_pos he)
  let V := Real.exp (P.w (bottom N))
  have vp : 0 < V := Real.exp_pos _
  refine ⟨bottom N + a, (ε/2/Real.exp ε)*V,by positivity,fun x hx hn small t => ?_⟩
  obtain ⟨r,eq,ar⟩ := circle_lift (x (bottom N + a))
  let y := sh a x - wave P (r/V)
  have hy : Law P y := (hx.shift _).sub (wave_law _ _)
  have hn' : y ≠ 0 := by
    intro e
    have e1 := congrArg (sh (-a)) (sub_eq_zero.mp e)
    rw [sh_sh,neg_add_cancel,sh_zero,sh_wave] at e1
    exact hn _ e1
  have h0 : y (bottom N) = 0 := by
    change x (bottom N + a) - (↑((r/V)*V):T) = 0
    rw [div_mul_cancel₀ _ vp.ne', eq, sub_self]
  obtain ⟨g,hg,ht⟩ := hN y hy hn' h0 t
  have gh : |P.w (k • g)| < ε := hg.trans (half_lt_self he)
  refine ⟨g,gh,(dist_triangle _ (y (k • g)) _).trans_lt ?_⟩
  have bd : dist (x (a + k • g)) (y (k • g)) < ε/2 := by
    rw [dist_eq_norm, add_comm a]
    change ‖x (k • g + a) - (x (k • g + a) - wave P (r/V) (k • g))‖ < _
    rw [sub_sub_cancel]
    apply (wave_norm P _ _).trans_lt
    rw [abs_div,abs_of_pos vp,ar]
    have e' := Real.exp_le_exp.mpr ((le_abs_self _).trans gh.le)
    apply (mul_le_mul_of_nonneg_left e' (by positivity : 0 ≤ ‖x (bottom N + a)‖ / V)).trans_lt
    rw [← lt_div_iff₀ (Real.exp_pos _), div_lt_iff₀ vp]
    exact small
  linarith

#print axioms Base.amplify

end
end Rotor

end ThreeCubesResearch.QC
