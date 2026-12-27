import Dec27NinthLine

/-! A quantitative obstruction for every primitive geometric direction. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

def ninthForm (a b : ℤ) := a^6+a^3*b^3+b^6

variable {n a b x y z D l s u : ℤ}

theorem common (h : IsCoprime a b) : IsCoprime (ninthForm a b) (a^2*(a*b)*b^2) := by
  have ca : IsCoprime (ninthForm a b) a := by
    rw [show ninthForm a b = b^6+(a^5+a^2*b^3)*a by unfold ninthForm;ring]
    exact h.symm.pow_left.add_mul_right_left _
  have cb : IsCoprime (ninthForm a b) b := by
    rw [show ninthForm a b = a^6+(b^5+b^2*a^3)*b by unfold ninthForm;ring]
    exact h.pow_left.add_mul_right_left _
  exact (ca.pow_right.mul_right (ca.mul_right cb)).mul_right cb.pow_right

theorem size (a b : ℤ) : a^6+b^6≤2*ninthForm a b := by
  unfold ninthForm
  nlinarith [sq_nonneg (a^3+b^3)]

theorem positive (h : IsCoprime a b) : 0<ninthForm a b := by
  obtain ⟨i,j,h⟩ := h
  have t : 0<a^6+b^6 := by
    by_cases e : a=0
    · have : b≠0 := by intro g;simp [g,e] at h
      positivity
    positivity
  linarith [size a b]

theorem Line.geometric (h : Line n (a^2) (a*b) (b^2) x y z D l s u)
    (hc : IsCoprime a b) : D=ninthForm a b ∧
    ∀ g : ℤ, g∣D → g∣l → g∣3*n := by
  have d := h.lead.symm
  unfold F at d
  have e : D=ninthForm a b := by rw [d];unfold ninthForm;ring
  refine ⟨e,fun g hd hl => ?_⟩
  exact ((common hc).of_isCoprime_of_dvd_left (e ▸ hd)).dvd_of_dvd_mul_left
    (h.content hd hl)

theorem Line.bound (h : Line n (a^2) (a*b) (b^2) x y z D l s u)
    (hc : IsCoprime a b) (hn : n≠0) (hl : D∣l) :
    a^6+b^6≤6*|n| := by
  obtain ⟨e,hg⟩ := h.geometric hc
  have hd : 0<D := by rw [e];exact positive hc
  have q := Int.le_of_dvd (abs_pos.mpr (show 3*n≠0 by omega))
    ((dvd_abs ..).mpr (hg D dvd_rfl hl))
  rw [abs_mul,show |(3:ℤ)|=3 by decide] at q
  linarith [size a b]

#print axioms Line.geometric
#print axioms Line.bound

end ThreeCubesResearch.Ninth
