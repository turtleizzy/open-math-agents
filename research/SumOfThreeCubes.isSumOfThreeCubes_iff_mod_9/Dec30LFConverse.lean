import Dec30LFLinear

/-! The frequency test is also necessary after shrinking the tested radius by a factor of twenty-four. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

theorem arc_of_short (h : pair v u = a)
    (s : ∀ i, 24*r*|(u i).valMinAbs| ≤ q) : Arc r v a := by
  intro k p
  let z (i : Fin 3) := ((k • v) i).valMinAbs * (u i).valMinAbs
  have e : k*a = ((∑ i, z i : ℤ):ZMod q) := by
    rw [←h,pair]
    simp [z,mul_sum,mul_assoc]
  have b (i : Fin 3) : 12*|z i| ≤ q := by
    unfold z
    rw [abs_mul]
    have t := mul_le_mul_of_nonneg_right (p i) (abs_nonneg (u i).valMinAbs)
    linarith only [s i,t]
  have l := centered_le _ _ e
  rw [Fin.sum_univ_three] at l
  have j := l.trans ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  linarith only [j,b 0,b 1,b 2]

theorem Arc.lift (p : 0 < r) (h : Arc r v a) :
    ∃ z : Fin 3 → ℤ, (∀ i, r*|z i| < q) ∧ pair v (fun i => z i) = a := by
  obtain ⟨u,e,s⟩ := h.short p
  exact ⟨fun i => (u i).valMinAbs,s,by simpa using e⟩

#print axioms arc_of_short
#print axioms Arc.lift

end
end ThreeCubesResearch.LF
