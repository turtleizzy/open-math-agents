import Dec27IDMomentDivisor

/-! A repeated slope at levels divisible exactly once by three has
neither of the two exceptional linear factors at three. -/
namespace ThreeCubesResearch.ID.Translate.Moment

variable {a b c n z : ℤ}

theorem coprime_three {a : ℤ} (ha : ¬3∣a) : IsCoprime a 3 := by
  rcases show a%3=1 ∨ a%3=2 by omega with h|h
  · exact ⟨1,-(a/3),by omega⟩
  · exact ⟨-1,a/3+1,by omega⟩

theorem step_one (hn : 3∣n) (hz : ¬3∣z) (hb : ¬3∣b)
    (he : z^3*b^2*(c+b)^4*(2*c-b)^4*(3*c^2-2*b*c+b^2)=
      n*(8*c^3-9*b*c^2+6*b^2*c-b^3)^3) : 3∣c+b := by
  by_contra hc
  have hq : ¬3∣2*c-b := by omega
  have h₁ := (coprime_three hz).symm
  have h₂ := (coprime_three hb).symm
  have h₃ := (coprime_three hc).symm
  have h₄ := (coprime_three hq).symm
  have hcin : IsCoprime 3 (z^3*b^2*(c+b)^4*(2*c-b)^4) :=
    ((h₁.pow_right.mul_right h₂.pow_right).mul_right h₃.pow_right).mul_right h₄.pow_right
  obtain ⟨k,hk⟩ := hcin.dvd_of_dvd_mul_left (show 3∣z^3*b^2*(c+b)^4*(2*c-b)^4*(3*c^2-2*b*c+b^2) by rw [he];exact dvd_mul_of_dvd_left hn _)
  exact hc (h₂.dvd_of_dvd_mul_left ⟨k-c^2+b*c,by linear_combination hk⟩)

theorem step_two (hn : ¬9∣n) (hb : ¬3∣b) (hc : 3∣c+b)
    (he : z^3*b^2*(c+b)^4*(2*c-b)^4*(3*c^2-2*b*c+b^2)=
      n*(8*c^3-9*b*c^2+6*b^2*c-b^3)^3) : False := by
  obtain ⟨u,hu⟩ := hc
  have hv : 2*c-b=3*(2*u-b) := by omega
  let V := -8*b^3+48*b^2*u-99*b*u^2+72*u^3
  have hr : 8*c^3-9*b*c^2+6*b^2*c-b^3=3*V := by
    rw [show c=3*u-b by omega]
    unfold V
    ring
  have hV : ¬3∣V := by
    intro h
    have hb' : IsCoprime 3 (b^3) := (coprime_three hb).symm.pow_right
    obtain ⟨k,hk⟩ := h
    unfold V at hk
    have hh : (3:ℤ)∣b^3 := ⟨k+3*b^3-16*b^2*u+33*b*u^2-24*u^3,by linear_combination hk⟩
    exact (by decide : ¬(3:ℤ)∣1) (hb'.dvd_of_dvd_mul_right (by simpa using hh))
  have hco : IsCoprime 9 (V^3) := (show IsCoprime (3^2:ℤ) (V^3) from
    (coprime_three hV).symm.pow_left.pow_right)
  apply hn
  apply hco.dvd_of_dvd_mul_right
  rw [hr,hu,hv] at he
  refine ⟨27*z^3*b^2*u^4*(2*u-b)^4*(3*c^2-2*b*c+b^2),?_⟩
  apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
  linear_combination -he

theorem regular (hn : 3∣n) (hn' : ¬9∣n) (hz : ¬3∣z) (hc : IsCoprime a b)
    (he : z^3*scalar a b^4*(a^2+2*b^2)=n*b*numerator a b^3) :
    ¬3∣a+b := by
  intro hr
  have hb : ¬3∣b := by
    intro hb
    have ha : 3∣a := by omega
    exact (by decide : ¬(3:ℤ)∣1) (hc.isUnit_of_dvd' ha hb).dvd
  obtain ⟨c,hc'⟩ := hr
  have hs : scalar a b=9*((c+b)*(2*c-b)) := by unfold scalar;rw [show a=3*c-b by omega];ring
  have ht : a^2+2*b^2=3*(3*c^2-2*b*c+b^2) := by rw [show a=3*c-b by omega];ring
  have hu : numerator a b=27*(8*c^3-9*b*c^2+6*b^2*c-b^3) := by
    unfold numerator;rw [show a=3*c-b by omega];ring
  rw [hs,ht,hu] at he
  have hf : z^3*b^2*(c+b)^4*(2*c-b)^4*(3*c^2-2*b*c+b^2)=
      n*b^3*(8*c^3-9*b*c^2+6*b^2*c-b^3)^3 := by
    apply mul_left_cancel₀ (show (19683:ℤ)≠0 by decide)
    linear_combination b^2*he
  have hh : ¬9∣n*b^3 := by
    have hco : IsCoprime 9 (b^3) := (show IsCoprime (3^2:ℤ) (b^3) from
      (coprime_three hb).symm.pow_left.pow_right)
    exact fun h => hn' (hco.dvd_of_dvd_mul_right h)
  exact step_two hh hb (step_one (dvd_mul_of_dvd_left hn _) hz hb hf) hf

#print axioms regular

end ThreeCubesResearch.ID.Translate.Moment
