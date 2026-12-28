import Dec27IDGeneralRational

/-! A fourth-power-free level forces a primitive denominator to disappear. -/
namespace ThreeCubesResearch.ID.Translate.Moment

variable {n R F : ℤ}

def Free (n : ℤ) := ∀ d : ℤ, d^4∣n → d∣1

theorem divide (hn : Free n) (hf : F≠0) (h : F^4∣n*R^3) : F∣R := by
  let r := (R:ℚ)/F
  let a := r.num
  let b := (r.den:ℤ)
  have hc : IsCoprime a b := r.isCoprime_num_den
  have hbr : b*R=F*a := by
    apply Int.cast_injective (α:=ℚ)
    unfold a b
    push_cast
    rw [←Rat.mul_den_eq_num]
    unfold r
    have hF : (F:ℚ)≠0 := by exact_mod_cast hf
    field_simp
  obtain ⟨m,hm⟩ := hc.symm.dvd_of_dvd_mul_right (show b∣F*a from ⟨R,hbr.symm⟩)
  have hb : b^4∣n := by
    have hcp : IsCoprime (b^4) (a^3) := hc.symm.pow_left.pow_right
    apply hcp.dvd_of_dvd_mul_right
    obtain ⟨k,hk⟩ := h
    refine ⟨m*k,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 hf)
    calc
      _ = n*(F*a)^3 := by ring
      _ = n*(b*R)^3 := by rw [hbr]
      _ = b^3*(n*R^3) := by ring
      _ = b^3*(F^4*k) := by rw [hk]
      _ = _ := by rw [hm]; ring
  obtain ⟨u,hu⟩ := hn _ hb
  exact ⟨u*a,by linear_combination R*hu+u*hbr⟩

def scalar (a b : ℤ) := (a+4*b)*(2*a-b)
def numerator (a b : ℤ) := 8*a^3-3*a^2*b+24*a*b^2+8*b^3

theorem divisors {a b : ℤ} (hc : IsCoprime a b)
    (h : scalar a b ∣ b*numerator a b) : a+4*b∣648 ∧ 2*a-b∣324 := by
  obtain ⟨k,hk⟩ := h
  unfold numerator scalar at hk
  constructor
  · have hu : IsCoprime (a+4*b) (b^4) := by
      rw [mul_comm (4:ℤ) b]
      exact (hc.add_mul_left_left 4).pow_right
    apply hu.dvd_of_dvd_mul_right
    exact ⟨b*(8*a^2-35*a*b+164*b^2)-(2*a-b)*k,by linear_combination -hk⟩
  · have hu : IsCoprime (2*a-b) (a^4) := by
      rw [show 2*a-b= -b+a*2 by ring]
      exact (hc.symm.neg_left.add_mul_left_left 2).pow_right
    apply hu.dvd_of_dvd_mul_right
    refine ⟨(a+4*b)*k+(8*a^3-3*a^2*b+24*a*b^2+8*b^3)+2*a*(8*b^2+40*a*b+77*a^2),?_⟩
    linear_combination hk

#print axioms divide
#print axioms divisors

end ThreeCubesResearch.ID.Translate.Moment
