import Mathlib

/-! Drift of active coefficient indices and the endpoint price implication. -/
namespace ThreeCubesResearch.IX.Axis

section
variable {ι : Type*} {a j : ι → ℝ} {L : ℝ}

def Weight (a j : ι → ℝ) (L : ℝ) (i : ι) (x : ℝ) := a i + (L - j i)*x

def Active (a j : ι → ℝ) (L : ℝ) (x : ℝ) (i : ι) : Prop :=
  ∀ k : ι, Weight a j L i x ≤ Weight a j L k x

theorem drift {x y : ℝ} {i k : ι} (hxy : x < y)
    (hx : Active a j L x i) (hy : Active a j L y k) : j i ≤ j k := by
  have h1 := hx k
  have h2 := hy i
  unfold Weight at h1 h2
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)]

theorem start_support {x : ℝ} {i : ι} (hx : 0 < x) (hi : a i = 0)
    (h : 0 < Weight a j L i x) : j i < L := by
  rw [Weight,hi,zero_add] at h
  exact sub_pos.mp (pos_of_mul_pos_left h hx.le)

theorem end_support {x : ℝ} {i : ι} (hx : x < 0) (hi : a i = 0)
    (h : 0 < Weight a j L i x) : L < j i := by
  rw [Weight,hi,zero_add] at h
  by_contra! hl
  exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hx.le)

/-- Fix one zero-order index. Near zero all positive-order indices
are strictly more expensive than this fixed index. -/
theorem finite_slack (I : Finset ι) (a j : ι → ℝ) (L : ℝ)
    {k : ι} (hk : a k = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ I, 0 < a i → ∀ x : ℝ, 0 < x → x < δ →
      Weight a j L k x < Weight a j L i x := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    by_cases hc : 0 < a i ∧ j k < j i
    · obtain ⟨ha,hj⟩ := hc
      have hp := sub_pos.mpr hj
      refine ⟨min δ (a i/(j i-j k)),lt_min hδ (div_pos ha hp),?_⟩
      intro v hv h0 x hx hx'
      rcases lt_min_iff.mp hx' with ⟨h₁,h₂⟩
      rcases Finset.mem_insert.mp hv with rfl|hv
      · unfold Weight
        nlinarith [(lt_div_iff₀ hp).mp h₂]
      · exact h v hv h0 x hx h₁
    · refine ⟨δ,hδ,?_⟩
      intro v hv h0 x hx hx'
      rcases Finset.mem_insert.mp hv with rfl|hv
      · push Not at hc
        have hj := hc h0
        unfold Weight
        nlinarith
      · exact h v hv h0 x hx hx'

/-- On either interior side, orient the displacement positively.
In the reverse direction negate j and L. The last hypothesis says
that if the price vanishes, an active denominator is impossible
strictly inside the run. -/
theorem endpoint_fee [Finite ι] {e b : ℝ} {D : ι → Prop}
    (he : 0 < e) (h0 : ∀ i, 0 ≤ a i) (hk : ∃ k, a k = 0)
    (hit : ∀ x : ℝ, 0 < x → x < e → ∃ i, Active a j L x i)
    (dom : ∀ i, a i = 0 → ∃ k, D k ∧ a k = 0 ∧ j i ≤ j k)
    (pay : ∀ x : ℝ, 0 < x → x < e → ∀ i, Active a j L x i → D i → 0 < b) :
    0 < b := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨k,hk⟩ := hk
  obtain ⟨δ,hδ,hsl⟩ := finite_slack Finset.univ a j L hk
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min he hδ)
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx'
  obtain ⟨i,hi⟩ := hit x hx hx₁
  have hai : a i = 0 := by
    rcases (h0 i).eq_or_lt with h|h
    · exact h.symm
    · exact False.elim ((hsl i (Finset.mem_univ _) h x hx hx₂).not_ge (hi k))
  obtain ⟨v,hv,hav,hjv⟩ := dom i hai
  have hv' : Weight a j L v x ≤ Weight a j L i x := by
    unfold Weight
    nlinarith
  exact pay x hx hx₁ v (fun w => hv'.trans (hi w)) hv

end

#print axioms drift
#print axioms start_support
#print axioms end_support
#print axioms finite_slack
#print axioms endpoint_fee

end ThreeCubesResearch.IX.Axis
