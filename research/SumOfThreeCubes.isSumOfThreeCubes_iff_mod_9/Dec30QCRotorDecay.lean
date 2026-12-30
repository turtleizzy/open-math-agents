import Dec30QCRotorReach

/-! A real frequency cannot decay on the small positive scales. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem Base.range (P : Base) : DenseRange P.w := by
  apply dense_iff_exists_between.mpr
  intro a b h
  obtain ⟨g,hg⟩ := P.dense h
  exact ⟨P.w g,⟨g,rfl⟩,hg⟩

theorem wave_decay (P : Base) {r C : ℝ}
    (h : ∀ g, ‖wave P r (-g)‖^3 ≤ C * Real.exp (P.w g)) : r = 0 := by
  let K (t : ℝ) := ‖(↑(|r| * Real.exp (-t)) : T)‖^3 ≤ C * Real.exp t
  have hk : ∀ t, K t := by
    intro t
    refine P.range.induction_on (p:=K) t ?_ ?_
    · have hc : Continuous (fun t : ℝ => (↑(|r| * Real.exp (-t)):T)) :=
        (AddCircle.continuous_mk' _).comp (by fun_prop)
      exact isClosed_le (hc.norm.pow _) (by fun_prop)
    · intro g
      specialize h g
      rw [wave,map_neg] at h
      unfold K
      rcases abs_choice r with e | e
      · rwa [e]
      · rwa [e,neg_mul,AddCircle.coe_neg,norm_neg]
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt (8*C*|r|)
  have pos : 0 < |r| / ((n:ℝ)+1/2) := by have := abs_pos.mpr ne; positivity
  have e := hk (Real.log (|r| / ((n:ℝ)+1/2)))
  unfold K at e
  have id : |r| * (|r| / ((n:ℝ)+1/2))⁻¹ = n+1/2 := by
    rw [inv_div,mul_div_cancel₀ _ (abs_ne_zero.mpr ne)]
  have nu : (↑(n:ℝ) : T) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨(n:ℤ),by simp⟩
  rw [Real.exp_neg,Real.exp_log pos,id, AddCircle.coe_add,nu,zero_add,
    AddCircle.norm_half_period_eq, abs_one, ← mul_div_assoc,
    le_div_iff₀ (by positivity)] at e
  linarith

theorem wave_torsion (P : Base) {r : ℝ} (hm : 0 < m)
    (h : m • wave P r = 0) : r = 0 := by
  rw [wave_nsmul] at h
  have e : (m:ℝ)*r = 0 := wave_decay P (C:=0) (by simp [h])
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

#print axioms wave_decay
#print axioms wave_torsion

end
end Rotor

end ThreeCubesResearch.QC
