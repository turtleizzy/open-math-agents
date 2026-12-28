import Dec27IDGeneralPortion

/-! An even denominator is impossible for an affine jet at any even
level not divisible by eight. All three offsets and the multiplier
may be rational. -/
namespace ThreeCubesResearch.ID.Translate
namespace JetTwo

variable {n D a b c x y z e f : ℤ}

theorem cube_mod_two (x : ℤ) : 2 ∣ x^3-x := by
  rcases (show 2∣x ∨ 2∣x-1 by omega) with ⟨u,rfl⟩ | ⟨u,hu⟩
  · exact ⟨4*u^3-u,by ring⟩
  · rw [show x=2*u+1 by omega]
    exact ⟨4*u^3+6*u^2+2*u,by ring⟩

theorem square_odd (h : ¬ 2∣a) : 8∣a^2-1 := by
  rcases (show 4∣a-1 ∨ 4∣a+1 by omega) with ⟨u,hu⟩ | ⟨u,hu⟩
  · rw [show a=4*u+1 by omega]
    exact ⟨2*u^2+u,by ring⟩
  · rw [show a=4*u-1 by omega]
    exact ⟨2*u^2-u,by ring⟩

theorem pair (ha : ¬2∣a) (hb : ¬2∣b) (hc : 2∣c)
    (ht : x^3+y^3+z^3=n) (hn : 2∣n)
    (h : 8∣x*a^2+y*b^2+z*c^2) : 8∣n := by
  have h₁ : 8∣x*a^2-x := by
    rw [show x*a^2-x=x*(a^2-1) by ring]
    exact dvd_mul_of_dvd_right (square_odd ha) _
  have h₂ : 8∣y*b^2-y := by
    rw [show y*b^2-y=y*(b^2-1) by ring]
    exact dvd_mul_of_dvd_right (square_odd hb) _
  obtain ⟨r,rfl⟩ := hc
  have h₃ : 4∣z*(2*r)^2 := ⟨z*r^2,by ring⟩
  have he : 2∣z := by
    have ex := cube_mod_two x
    have ey := cube_mod_two y
    have ez := cube_mod_two z
    omega
  obtain ⟨w,hw⟩ := he
  have h₄ : 8∣z*(2*r)^2 := ⟨w*r^2,by rw [hw];ring⟩
  have h₅ : 8∣x+y := by omega
  have h₆ : 8∣x^3+y^3 := by
    rw [show x^3+y^3=(x+y)*(x^2-x*y+y^2) by ring]
    exact dvd_mul_of_dvd_left h₅ _
  have h₇ : 8∣z^3 := ⟨w^3,by rw [hw];ring⟩
  omega

theorem mixed_eight (h : Contact n D a b c x y z e f) (hf : f≠0)
    (hc : IsCoprime e f) (hn : 2∣n) (hd : 2∣D) :
    8∣x*a^2+y*b^2+z*c^2 := by
  obtain ⟨j,hj⟩ := h.scalar hc
  have hL := (h.coefficients hf hj).1
  suffices 8∣D*f*j*(f+2*e) by omega
  obtain ⟨u,rfl⟩ := hd
  by_cases h₂ : 2∣f
  · obtain ⟨v,rfl⟩ := h₂
    exact ⟨u*v*j*(v+e),by ring⟩
  obtain ⟨v,hv⟩ := square_odd h₂
  obtain ⟨w,rfl⟩ := hn
  have hj' : 4∣j := by
    refine ⟨w*u-2*v*j,?_⟩
    linear_combination -hj-j*hv
  obtain ⟨i,rfl⟩ := hj'
  exact ⟨u*f*i*(f+2*e),by ring⟩

theorem contact_eight (h : Contact n D a b c x y z e f) (hf : f≠0)
    (hc : IsCoprime e f) (hn : 2∣n) (hd : 2∣D)
    (hp : ¬(2∣a ∧ 2∣b ∧ 2∣c)) : 8∣n := by
  have habc : 2∣a+b+c := by
    have hh : 2∣a^3+b^3+c^3 := by rw [h.source];exact dvd_mul_of_dvd_left hn _
    have ea := cube_mod_two a
    have eb := cube_mod_two b
    have ec := cube_mod_two c
    omega
  rcases (show (¬2∣a ∧ ¬2∣b ∧ 2∣c) ∨ (¬2∣b ∧ ¬2∣c ∧ 2∣a) ∨
      (¬2∣c ∧ ¬2∣a ∧ 2∣b) by omega) with H|H|H
  · exact pair H.1 H.2.1 H.2.2 h.target hn (mixed_eight h hf hc hn hd)
  · exact pair H.1 H.2.1 H.2.2 h.cycle.target hn (mixed_eight h.cycle hf hc hn hd)
  · exact pair H.1 H.2.1 H.2.2 h.cycle.cycle.target hn (mixed_eight h.cycle.cycle hf hc hn hd)

end JetTwo

theorem RationalJet.odd_denominator {n D a b c x y z : ℤ} {U V W d : ℚ}
    (h : RationalJet n ((a:ℚ)/D) ((b:ℚ)/D) ((c:ℚ)/D) U V W d)
    (hd : D≠0) (hn : 2∣n) (h₈ : ¬8∣n) (hp : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (hx : (x:ℚ)=U+d*((a:ℚ)/D)) (hy : (y:ℚ)=V+d*((b:ℚ)/D))
    (hz : (z:ℚ)=W+d*((c:ℚ)/D)) : ¬2∣D := by
  have he : d=(d.num:ℚ)/(d.den:ℤ) := by rw [Int.cast_natCast,d.num_div_den]
  rw [he] at h hx hy hz
  have hf : (d.den:ℤ)≠0 := by exact_mod_cast d.den_ne_zero
  intro h₂
  exact h₈ (JetTwo.contact_eight (h.contact hd hf hx hy hz) hf
    d.isCoprime_num_den hn h₂ hp)

#print axioms RationalJet.odd_denominator
end ThreeCubesResearch.ID.Translate
