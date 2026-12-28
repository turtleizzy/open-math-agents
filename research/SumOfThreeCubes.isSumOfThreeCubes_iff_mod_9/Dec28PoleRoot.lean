import Dec28PoleOrders

/-! No pole of the leading ratio survives the two multiplicity restrictions on a short edge. -/
namespace ThreeCubesResearch.Pole

/-- A pole at a finite nonzero root. Here l is its multiplicity in A. -/
theorem finite_pole {s M r e V p d l : ℤ}
    (hn : ¬(3:ℤ) ∣ e) (hM : 3 ∣ M) (hs : 0 < s)
    (hp : 0 < p) (lim : 3*p ≤ l) (width : s*l ≤ 24)
    (mult : ¬(3:ℤ) ∣ s → 3 ∣ l)
    (eq : (s*(e-3*V)-3*M*r)*p = 3*s*d*l) : False := by
  have three : 3 ≤ l := by omega
  have h₁ := mul_le_mul_of_nonneg_left three hs.le
  have sb : s ≤ 8 := by omega
  obtain ⟨a,b⟩ := resonance hn hM (by omega) eq
  by_cases h : 3 ∣ s
  · have h₂ := mul_le_mul_of_nonneg_right (show 3 ≤ s by omega) (show 0 ≤ l by omega)
    omega
  have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ s by omega) (show 0 ≤ l by omega)
  have h₃ := b (mult h)
  omega

/-- The only end which can support a pole when the largest exponent M is positive. -/
theorem end_pole {s M r e V p d j : ℤ}
    (hn : ¬(3:ℤ) ∣ e) (hM : 3 ∣ M) (top : M ≤ 12) (hs : 0 < s)
    (hp : 0 < p) (lim : p < j) (order : s ∣ p) (width : 0 < M-j)
    (step : s ∣ M-j) (mult : ¬(3:ℤ) ∣ s → 3 ∣ j)
    (eq : (s*(e-3*V)-3*M*r)*p = 3*s*d*j) : False := by
  have s₁ := Int.le_of_dvd hp order
  have s₂ := Int.le_of_dvd width step
  have hj : 3 ∣ j := by
    by_cases h : 3 ∣ s
    · have hh := dvd_trans h step
      omega
    exact mult h
  have bound := (resonance hn hM (by omega) eq).2 hj
  omega

end ThreeCubesResearch.Pole
