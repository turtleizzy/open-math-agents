import Dec28CycloScale

/-! Either sign on each factor, with fixed slack in both congruences. -/
namespace ThreeCubesResearch.CycloGap

variable {P D A G i n l N p r W x δ q : ℤ}

theorem scaled_bound (s : Seed P D A G n l) (hq : q≠0) (i N b : ℤ) :
    ∃ H : ℤ, ∀ p r W x δ : ℤ, Point P D A n l N p r W x δ → r^2≤b*|p| →
      (i=0 ∨ i=1) →
      L P D p ∣ q*(P*δ-(2*i-1)*G*p) → W ∣ q*(P*δ+G*p) → r≤H := by
  let Q := 3*P^2*q
  have hQ : Q≠0 := mul_ne_zero (mul_ne_zero (by decide : (3:ℤ)≠0)
    (pow_ne_zero 2 s.P0)) hq
  obtain ⟨H,f⟩ := bounded (s.dilate hQ) i (Q^6*N) (Q^4*b)
  refine ⟨max 0 H,?_⟩
  intro p r W x δ h y sel u v
  by_cases hr : r≤0
  · exact hr.trans (le_max_left _ _)
  have g : (Q^2*r)^2≤Q^4*b*|p| := by
    rw [show (Q^2*r)^2=Q^4*r^2 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left y (by positivity)
  obtain ⟨t,ht⟩ := h.dilate sel (h.joint u v)
  have m := f p (Q^2*r) W x (δ^2) t ht g
  have d : r≤Q^2*r := le_mul_of_one_le_left (by omega) (one_sq hQ)
  exact (d.trans m).trans (le_max_right _ _)

def Choice (m q Y Z : ℤ) : Prop := m∣q*(Y-Z) ∨ m∣q*(Y+Z)

theorem Point.neg (h : Point P D A n l N p r W x δ) : Point P D A n l N p r W x (-δ) :=
  ⟨h.quad,h.back,h.linear,by rw [neg_sq];exact h.height⟩

theorem Choice.neg {m Y Z : ℤ} (h : Choice m q Y Z) : Choice m q (-Y) Z := by
  rcases h with h|h
  · exact Or.inr (by rw [show q*(-Y+Z)= -(q*(Y-Z)) by ring];exact dvd_neg.mpr h)
  exact Or.inl (by rw [show q*(-Y-Z)= -(q*(Y+Z)) by ring];exact dvd_neg.mpr h)

theorem both (s : Seed P D A G n l) (hq : q≠0) (N b : ℤ) :
    ∃ H : ℤ, ∀ p r W x δ : ℤ, Point P D A n l N p r W x δ → r^2≤b*|p| →
      Choice (L P D p) q (P*δ) (G*p) →
      Choice W q (P*δ) (G*p) → r≤H := by
  obtain ⟨H,f⟩ := scaled_bound s hq 0 N b
  obtain ⟨J,g⟩ := scaled_bound s hq 1 N b
  refine ⟨max H J,?_⟩
  intro p r W x δ h y u v
  have aux (z : ℤ) (e : Point P D A n l N p r W x z)
      (a : Choice (L P D p) q (P*z) (G*p)) (w : W∣q*(P*z+G*p)) : r≤max H J := by
    rcases a with a|a
    · apply le_max_of_le_right
      exact g p r W x z e y (Or.inr rfl) (by norm_num;exact a) w
    apply le_max_of_le_left
    apply f p r W x z e y (Or.inl rfl) _ w
    simpa using a
  rcases v with v|v
  · apply aux (-δ) h.neg
    · rw [mul_neg]; exact u.neg
    rw [show q*(P*(-δ)+G*p)= -(q*(P*δ-G*p)) by ring]
    exact dvd_neg.mpr v
  exact aux δ h u v

#print axioms both

end ThreeCubesResearch.CycloGap
