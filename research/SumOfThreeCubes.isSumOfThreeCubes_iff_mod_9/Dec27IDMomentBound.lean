import Dec27IDMomentResidue

/-! A repeated slope requires a fourth-power divisor. -/
namespace ThreeCubesResearch.ID.Translate.Moment

variable {a b n z : ℤ}

theorem bound {u d : ℤ} (hd : 0<d) (h : u∣d) : -d≤u ∧ u≤d := by
  have h₁ := Int.le_of_dvd hd h
  have h₂ := Int.le_of_dvd hd (neg_dvd.mpr h)
  omega

theorem must_repeat (hn : 3∣n) (hn' : ¬9∣n) (hz : ¬3∣z) (hc : IsCoprime a b)
    (he : z^3*scalar a b^4*(a^2+2*b^2)=n*b*numerator a b^3)
    (ha : a≠0) (hb : b≠0) : ¬Free n := by
  intro h
  have h₀ := regular hn hn' hz hc he
  have h₁ : ¬3∣a+4*b := by omega
  have h₂ : ¬3∣2*a-b := by omega
  have hu : IsCoprime (a+4*b) (3^4) := (coprime_three h₁).pow_right
  have hv : IsCoprime (2*a-b) (3^4) := (coprime_three h₂).pow_right
  have hF : scalar a b≠0 := mul_ne_zero (by omega) (by omega)
  have hd : scalar a b^4∣n*(b*numerator a b)^3 :=
    ⟨z^3*b^2*(a^2+2*b^2),by linear_combination -b^2*he⟩
  obtain ⟨hA,hB⟩ := divisors hc (divide h hF hd)
  have hA' : a+4*b∣8 := hu.dvd_of_dvd_mul_left hA
  have hB' : 2*a-b∣4 := hv.dvd_of_dvd_mul_left hB
  have h₃ := bound (by decide : (0:ℤ)<8) hA'
  have h₄ := bound (by decide : (0:ℤ)<4) hB'
  have ha' : -2≤a := by omega
  have ha'' : a≤2 := by omega
  have hb' : -2≤b := by omega
  have hb'' : b≤2 := by omega
  revert ha hb hA' hB'
  interval_cases a <;> interval_cases b <;> decide

#print axioms must_repeat

end ThreeCubesResearch.ID.Translate.Moment
