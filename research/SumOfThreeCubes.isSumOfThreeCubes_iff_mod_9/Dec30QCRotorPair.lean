import Dec30QCRotorTargets

/-! Two nearly neutral shifts with a small difference. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem Base.near_pair (P : Base) (hk : 0 < k) (he : 0 < ε) (b : G) (x : X)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ g h : G, |P.w (k • g)| < ε ∧ |P.w (k • h)| < ε ∧
      k • g ≠ k • h ∧ ‖(sh (k • g) x - sh (k • h) x) b‖ < δ := by
  choose u hu hv using fun n => P.dense_m hk (tol_pos n)
  have ht : Tendsto (fun n => P.w (k • u n)) atTop (𝓝 0) :=
    vanishing fun n => by rw [abs_of_pos (hu n)]; exact hv n
  obtain ⟨w,f,hf,hw⟩ := CompactSpace.tendsto_subseq (fun i => sh (k • u i) x b)
  have hs (η : ℝ) (hh : 0 < η) : ∃ g : G,
      0 < P.w (k • g) ∧ P.w (k • g) < η ∧ dist (sh (k • g) x b) w < δ/2 := by
    obtain ⟨j,hj,hj'⟩ := (((ht.comp hf.tendsto_atTop).eventually (gt_mem_nhds hh)).and
      ((Metric.tendsto_nhds.mp hw) _ (half_pos hd))).exists
    exact ⟨u (f j),hu _,hj,hj'⟩
  obtain ⟨g,h1,h2,h3⟩ := hs ε he
  obtain ⟨g',j1,j2,j3⟩ := hs _ h1
  refine ⟨g,g',by rwa [abs_of_pos h1],by rw [abs_of_pos j1]; exact j2.trans h2,
    fun e => j2.ne (congrArg P.w e.symm),?_⟩
  rw [Pi.sub_apply,← dist_eq_norm]
  have := dist_triangle_right (sh (k • g) x b) (sh (k • g') x b) w
  linarith

theorem Base.pair_at (P : Base) (hk : 0 < k) (he : 0 < ε) (a : G)
    (hx : Law P x) (hn : ¬ Special P x) (t : T) :
    ∃ g h : G, |P.w (k • g)| < ε ∧ |P.w (k • h)| < ε ∧
      dist ((sh (k • g) x - sh (k • h) x) a) t < ε := by
  obtain ⟨b,δ,hd,hb⟩ := P.amplify hk (half_pos he) a
  obtain ⟨g,h,eg,eh,ne,sm⟩ := P.near_pair hk (half_pos he) b x hd
  obtain ⟨j,hj,close⟩ := hb _ ((hx.shift _).sub (hx.shift _)) (hx.moving hn ne) sm t
  refine ⟨j+g,j+h,?_,?_,?_⟩
  · rw [smul_add,map_add]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · rw [smul_add,map_add]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · rw [smul_add,smul_add,← sh_sh,← sh_sh,← sh_sub]
    exact close.trans (half_lt_self he)

#print axioms Base.pair_at

end
end Rotor

end ThreeCubesResearch.QC
