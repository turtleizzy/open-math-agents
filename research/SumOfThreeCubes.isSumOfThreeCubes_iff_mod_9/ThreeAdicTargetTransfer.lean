import CubicResidueLifts

namespace ThreeCubesResearch.ThreeAdicTargetTransfer

def Possible (n j : ℤ) : Prop := ∀ a : ℕ, ∃ s : ℤ, ¬3∣s ∧ (3:ℤ)^(a+2)∣j-n*s^3

private theorem signed {n j : ℤ} (hn : ¬3∣n) (hc : 9∣j-n ∨ 9∣j+n) : Possible n j := by
  have prime : Prime (3:ℤ) := by norm_num
  have cop := prime.coprime_iff_not_dvd.2 hn
  intro a
  rcases hc with h|h
  · obtain ⟨s,hs,he⟩ := CubicResidueLifts.at_three cop h a
    exact ⟨s,by omega,he⟩
  · have h' : 9∣(-j)-n := by omega
    obtain ⟨s,hs,he⟩ := CubicResidueLifts.at_three cop h' a
    refine ⟨-s,by omega,?_⟩
    rw [show j-n*(-s)^3 = -(-j-n*s^3) by ring]
    exact dvd_neg.mpr he

private theorem scale (n j : ℤ) (h : Possible n j) : Possible (3*n) (3*j) := by
  intro a
  obtain ⟨s,hs,v,hv⟩ := h a
  exact ⟨s,hs,3*v,by linear_combination 3*hv⟩

/-- Every admissible target outside 9ℤ can be replaced locally by one
of the five certified targets, to any desired 3-adic precision. -/
theorem classify {n : ℤ} (hm : n%9≠4 ∧ n%9≠5) (h9 : ¬9∣n) :
    ∃ j : ℤ, (j=1 ∨ j=2 ∨ j=3 ∨ j=6 ∨ j=12) ∧ Possible n j := by
  by_cases h : 3∣n
  · obtain ⟨b,rfl⟩ := h
    have hb : ¬3∣b := by omega
    have hb9 : b%9=1 ∨ b%9=2 ∨ b%9=4 ∨ b%9=5 ∨ b%9=7 ∨ b%9=8 := by omega
    rcases hb9 with h|h|h|h|h|h
    all_goals first
      | exact ⟨3,by decide,scale b 1 (signed hb (by omega))⟩
      | exact ⟨6,by decide,scale b 2 (signed hb (by omega))⟩
      | exact ⟨12,by decide,scale b 4 (signed hb (by omega))⟩
  · have hn9 : n%9=1 ∨ n%9=2 ∨ n%9=7 ∨ n%9=8 := by omega
    rcases hn9 with h1|h2|h7|h8
    all_goals first
      | exact ⟨1,by decide,signed h (by omega)⟩
      | exact ⟨2,by decide,signed h (by omega)⟩

#print axioms classify
end ThreeCubesResearch.ThreeAdicTargetTransfer
