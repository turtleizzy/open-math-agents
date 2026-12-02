import HBMTranslatedHeckeNearFactors

/-! A count of one gives uniqueness and simple multiplicity for all
zeros in the small disk about the left-hand boundary. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeNearUniqueness
open Complex Metric Finset HBMTranslatedHeckeLandauFactor HBMTranslatedHeckeLandauEstimate
  HBMTranslatedHeckeNearFactors HBMTranslatedHeckeLandauHorizontal
open scoped Classical

theorem root {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {u : ℂ}
    (near : ‖u+1/4‖≤1/16) (z : f u=0) : u∈roots f ∧ 0<mult f u := by
  have h : ‖u‖≤3/8 := by
    have r:=norm_sub_le (u+1/4) (1/4:ℂ)
    rw [add_sub_cancel_right,norm_div,norm_one,Complex.norm_ofNat] at r;linarith
  have hr : u∈roots f := (root_iff af fz (mem_closedBall_zero_iff.2 h)).2 z
  have p : zeros f u≠0 := (finite_support f).mem_toFinset.1 hr
  have n:=nonnegative af u
  exact ⟨hr,by unfold mult;omega⟩

theorem simple {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {η : ℝ} (one : nearCount f η≤1)
    {u : ℂ} (near : ‖u+1/4‖≤η/16) (small : ‖u+1/4‖≤1/16) (z : f u=0) : mult f u=1 := by
  obtain ⟨mem,pos⟩:=root af fz small z
  let n (u : ℂ) := if ‖u+1/4‖≤η/16 then mult f u else 0
  have lb : n u≤nearCount f η := Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) mem
  have ev : n u=mult f u:=if_pos near
  omega

theorem unique {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {η : ℝ} (one : nearCount f η≤1)
    {u w : ℂ} (nu : ‖u+1/4‖≤η/16) (nw : ‖w+1/4‖≤η/16)
    (su : ‖u+1/4‖≤1/16) (sw : ‖w+1/4‖≤1/16) (zu : f u=0) (zw : f w=0) : u=w := by
  by_contra ne
  obtain ⟨um,up⟩:=root af fz su zu
  obtain ⟨wm,wp⟩:=root af fz sw zw
  let n (z : ℂ) := if ‖z+1/4‖≤η/16 then mult f z else 0
  have sub : ({u,w} : Finset ℂ)⊆roots f := by intro z hz;simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl <;> assumption
  have lb : (∑ z∈({u,w} : Finset ℂ),n z)≤nearCount f η := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at lb
  dsimp only [n] at lb;rw [if_pos nu,if_pos nw] at lb;omega

#print axioms simple
#print axioms unique
end ThreeCubesResearch.HBMTranslatedHeckeNearUniqueness
