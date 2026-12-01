import ConvolutionBins

namespace OMA.GoldbachMainTerm

/-- The total-mass factor decreases as the prime increases. -/
theorem massFactor_antitone {x y : ℝ} (hx : 2 < x) (hxy : x ≤ y) :
    (y-1)/(y-2) ≤ (x-1)/(x-2) := by
  have expand (z : ℝ) (hz : 2 < z) : (z-1)/(z-2) = 1+(z-2)⁻¹ := by
    field_simp [show z-2 ≠ 0 by linarith]
    ring
  rw [expand y (hx.trans_le hxy), expand x hx]
  exact add_le_add_right (inv_anti₀ (by linarith) (by linarith)) 1

/-- A concavity estimate for the ratio entering the normalized moment. -/
theorem relativePower_antitone {α x y : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hx : 2 < x) (hxy : x ≤ y) :
    (y^α-1)/(y-2) ≤ (x^α-1)/(x-2) := by
  have hsec := (Real.concaveOn_rpow ha ha').antitoneOn_slope_gt
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show x ∈ {z ∈ Set.Ici (0:ℝ) | 1 < z} from ⟨by simpa using (by linarith : 0≤x),by linarith⟩)
    (show y ∈ {z ∈ Set.Ici (0:ℝ) | 1 < z} from ⟨by simpa using (by linarith : 0≤y),by linarith⟩) hxy
  simp only [slope_def_field, Real.one_rpow] at hsec
  have hmult := mul_le_mul hsec (massFactor_antitone hx hxy)
    (div_nonneg (by linarith : 0≤y-1) (by linarith : 0≤y-2))
    (div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by linarith) ha)) (by linarith : 0≤x-1))
  have ident (z : ℝ) (hz : 2 < z) : (z^α-1)/(z-1)*((z-1)/(z-2)) = (z^α-1)/(z-2) := by
    field_simp [show z-1 ≠ 0 by linarith, show z-2 ≠ 0 by linarith]
  rwa [ident y (hx.trans_le hxy),ident x hx] at hmult

/-- The moment-factor comparison used when replacing extra primes by the first
possible ones. It holds over the full real interval of admissible exponents. -/
theorem momentFactor_antitone {α x y : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hx : 2 < x) (hxy : x ≤ y) (hc : x^α < x-1) :
    (y-2)/(y-1-y^α) ≤ (x-2)/(x-1-x^α) := by
  have h := relativePower_antitone ha ha' hx hxy
  have hxpos : 0 < 1-(x^α-1)/(x-2) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have ident (z : ℝ) (hz : 2<z) : (1-(z^α-1)/(z-2))⁻¹ = (z-2)/(z-1-z^α) := by
    rw [one_sub_div (by linarith : z-2≠0), inv_div]
    ring_nf
  rw [← ident y (hx.trans_le hxy), ← ident x hx]
  exact inv_anti₀ hxpos (sub_le_sub_left h 1)

end OMA.GoldbachMainTerm
