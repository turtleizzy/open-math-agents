import Dec27IDSameRow

/-! A squarefree value gives actual marks with the required overlap. -/
namespace ThreeCubesResearch.ID.Same
open MixedResolventChord (d)
open HardQuadraticSecant (Mark On Aligned)

variable {a u v b w c n x y z : ℤ}

private theorem sixth (hb : ¬(3:ℤ)∣b) : ∃ k : ℤ, b^6=1+3*k := by
  obtain ⟨l,hl⟩ : ∃ l : ℤ, b^2=1+3*l := by
    obtain ⟨t,ht⟩ : ∃ t : ℤ, b=3*t+1 ∨ b=3*t-1 := ⟨(b+1)/3,by omega⟩
    rcases ht with h|h
    · exact ⟨3*t^2+2*t,by rw [h];ring⟩
    exact ⟨3*t^2-2*t,by rw [h];ring⟩
  exact ⟨l*(b^4+b^2+1),by linear_combination (b^4+b^2+1)*hl⟩

theorem Row.third (h : Row a u v b w c n x y z) : ∃ l : ℤ, c^3=8*u^3*a^6+3*l :=
  ⟨b*(b*u+4*v)*(c^2+2*u*a^2*c+4*u^2*a^4),
   by linear_combination (c^2+2*u*a^2*c+4*u^2*a^4)*h.hc⟩

theorem Row.hard (h : Row a u v b w c n x y z) (hb : ¬(3:ℤ)∣b)
    (ha : ¬(3:ℤ)∣a) (hn : Squarefree n) :
    3∣n ∧ ¬9∣n := by
  obtain ⟨k,hk⟩ := sixth hb
  obtain ⟨l,hl⟩ := h.third
  obtain ⟨i,hi⟩ := sixth ha
  constructor
  · exact ⟨(11+k+32*i)*u^3-3*u*a^2*c^2+4*l-n,
      by linear_combination h.level+u^3*hk+4*hl+32*u^3*hi⟩
  exact fun hd => Int.prime_three.not_isUnit (hn 3 hd)

theorem Row.primitive (h : Row a u v b w c n x y z) (hb : ¬(3:ℤ)∣b)
    (ha : ¬(3:ℤ)∣a) (hab : IsCoprime a b) (hn : Squarefree n) :
    Primitive a u b c (-3*u*a^3-b*x) n x y z ∧ ¬(3:ℤ)∣u := by
  have hu := h.uc hn
  have hbu : IsCoprime u b := by
    have hc : IsCoprime u (b*(3*(b*u+4*v))) := by
      have he : c+u*(-2*a^2)=b*(3*(b*u+4*v)) := by linear_combination h.hc
      rw [←he]
      exact hu.add_mul_left_right _
    exact hc.of_mul_right_left
  have ht : ¬(3:ℤ)∣u := by
    intro hd
    have hc : (3:ℤ)∣c := by
      rw [h.hc]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨i,j,hi⟩ := hu
    apply Int.prime_three.not_dvd_one
    rw [←hi]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hc _)
  have hc : c≠0 := by
    intro he
    have he' := h.hc
    rw [he] at he'
    have hd : (3:ℤ)∣u*a^2 := ⟨u*a^2+b*(b*u+4*v),by linear_combination he'⟩
    exact ha (Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_mul.mp hd).resolve_left ht))
  have h0 : b≠0 := by intro he;exact hb (by simp [he])
  exact ⟨⟨h.scale h0 hc,((Int.prime_three.coprime_iff_not_dvd.mpr hb).mul_left hbu).mul_left hab.pow_left,hu⟩,ht⟩

theorem Row.nonzero (h : Row a u v b w c n x y z) (hb : ¬(3:ℤ)∣b)
    (ha : ¬(3:ℤ)∣a) (hab : IsCoprime a b) (hn : Squarefree n) :
    d (-3*u*a^3-b*x) (a*c)≠0 ∧ u*d (-3*u*a^3-b*x) (a*c)-c^3≠0 := by
  obtain ⟨hp,hu⟩ := h.primitive hb ha hab hn
  constructor
  · intro hd
    have he := hp.d_eq
    rw [hd,show u^2*b^6=(u*b^3)^2 by ring] at he
    have hn' : 0<(u*b^3)^2 := sq_pos_of_ne_zero (mul_ne_zero
      (show u≠0 by intro h';exact hu (by simp [h'])) (pow_ne_zero 3 hp.bn))
    nlinarith [sq_nonneg (a*c)]
  intro he
  obtain ⟨k,hk⟩ := sixth hb
  obtain ⟨l,hl⟩ := h.third
  obtain ⟨i,hi⟩ := sixth ha
  apply hu
  apply Int.prime_three.dvd_of_dvd_pow (n:=3)
  exact ⟨(k-10-32*i)*u^3+u*a^2*c^2-4*l,by linear_combination -4*he+u*hp.d_eq+u^3*hk-4*hl-32*u^3*hi⟩

theorem Row.realize (h : Row a u v b w c n x y z) (hb : ¬(3:ℤ)∣b)
    (ha : ¬(3:ℤ)∣a) (hab : IsCoprime a b) (hn : Squarefree n) :
    (3∣n ∧ ¬9∣n) ∧ ∃ P Q : Mark ℤ, P.den≠0 ∧ Q.den≠0 ∧
      On n P ∧ On n Q ∧ On n (last x y z) ∧ Aligned P Q (last x y z) ∧ common P Q b := by
  obtain ⟨hp,_⟩ := h.primitive hb ha hab hn
  obtain ⟨hd,he⟩ := h.nonzero hb ha hab hn
  obtain ⟨h1,h2,h3,h4⟩ := hp.chord
  exact ⟨h.hard hb ha hn,_,_,mul_ne_zero hp.bn hd,mul_ne_zero hp.bn he,h1,h2,h3,h4,hp.common⟩

#print axioms Row.hard
#print axioms Row.primitive
#print axioms Row.nonzero
#print axioms Row.realize

end ThreeCubesResearch.ID.Same
