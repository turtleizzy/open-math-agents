import Dec30NXIntegralPoly

/-! The auxiliary polynomial times c^D tends to zero along the branch lying over a nonzero limiting ratio. -/

namespace ThreeCubesResearch.NX
open Polynomial Filter Topology

set_option maxHeartbeats 2000000

namespace Root.Runge

noncomputable def scaled (n Q : ℝ) (D : ℕ) (S : ℚ[X]) (T : ℕ → ℚ[X]) (x w : ℝ) :=
    ev w S*((n^2+n*Q*w)/x)^11*w^(10-D)-tailP T x w

theorem scaled_eq (n Q : ℝ) (D : ℕ) (S : ℚ[X]) (T : ℕ → ℚ[X]) (x w c : ℝ)
    (hd : D≤10) (hx : x≠0) (hw : c*w=1) (h : F n Q x w=0) :
    c^D*(ev w S*G n Q x w^11-w^(D+1)*tailP T x w)=
    w*scaled n Q D S T x w := by
  have g : G n Q x w=(n^2+n*Q*w)/x*w := by
    apply mul_left_cancel₀ hx
    rw [small h]
    field_simp
  have cc : c^D*w^D=1 := by rw [←mul_pow,hw,one_pow]
  have ww : w^11=w^D*w*w^(10-D) := by
    rw [←pow_succ,←pow_add,show D+1+(10-D)=11 by omega]
  rw [g,mul_pow,ww,pow_succ]
  unfold scaled
  linear_combination (w*(ev w S*((n^2+n*Q*w)/x)^11*w^(10-D)-tailP T x w))*cc

theorem scaled_lim (n Q : ℝ) (D : ℕ) (S : ℚ[X]) (T : ℕ → ℚ[X]) {x w : ℕ → ℝ} {α : ℝ}
    (hx : Tendsto x atTop (𝓝 α)) (hw : Tendsto w atTop (𝓝 0)) (hα : α≠0) :
    Tendsto (fun i => w i*scaled n Q D S T (x i) (w i)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => scaled n Q D S T (x i) (w i)) atTop
      (𝓝 (scaled n Q D S T α 0)) := by
    unfold scaled
    refine Tendsto.sub ?_ ?_
    · refine Tendsto.mul (Tendsto.mul (((ev_cont S).tendsto 0).comp hw) ?_) (hw.pow _)
      exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul hw)).div hx hα).pow _
    · unfold tailP
      exact tendsto_finsetSum _ (fun i _ =>
        (((ev_cont (T i)).tendsto 0).comp hw).mul (hx.pow i))
  simpa only [zero_mul] using hw.mul h

#print axioms scaled_eq
#print axioms scaled_lim
end Root.Runge

end ThreeCubesResearch.NX
