import Dec29ICNSectionBox

/-! Uniform density zero of integral triples lying on any rational section. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section

theorem density_zero (ε : ℝ) (he : 0<ε) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L : ℕ, L₀≤L → ∀ a b c : ℤ,
      ((sectionPoints L a b c).card:ℝ) ≤ ε*(L:ℝ)^3 := by
  obtain ⟨m,m0,s,h,b⟩ := hit_sift (ε/8) (by positivity)
  refine ⟨m,m0,?_⟩
  intro L l x y z
  have tags : m*(L/m+1)≤2*L := by
    have d := Nat.mul_div_le L m
    rw [mul_add,mul_one]
    omega
  calc
    _ ≤ ((s.card*(L/m+1)^3:ℕ):ℝ) := by exact_mod_cast box_bound m0 h
    _ = (s.card:ℝ)*(((L/m+1:ℕ):ℝ))^3 := by rw [Nat.cast_mul,Nat.cast_pow]
    _ ≤ ((m:ℝ)^3*(ε/8))*(((L/m+1:ℕ):ℝ))^3 := mul_le_mul_of_nonneg_right b (by positivity)
    _ = (ε/8)*((m*(L/m+1):ℕ):ℝ)^3 := by rw [Nat.cast_mul];ring
    _ ≤ (ε/8)*((2*L:ℕ):ℝ)^3 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr tags) _) (by positivity)
    _ = _ := by push_cast;ring

#print axioms density_zero
#print axioms hit_norm
#print axioms Shares.residue
#print axioms ban_count
#print axioms harmonic_diverges
end ThreeCubesResearch.ICN.Section
