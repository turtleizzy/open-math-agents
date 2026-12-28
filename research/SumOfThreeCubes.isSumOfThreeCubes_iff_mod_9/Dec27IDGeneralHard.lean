import Dec27IDGeneralContent
import Dec26TripleReciprocity

/-! At levels with exactly one factor of three, no exact source denominator
can contain three in an affine jet with rational parameters. -/
namespace ThreeCubesResearch.ID.Translate

open TripleReciprocity

variable {n D a b c x y z e f : ℤ}

theorem hard_axis (hn : Hard n) (h : x^3+y^3+z^3=n)
    (he : 9∣a^3+b^3+c^3) (hl : 3∣x*a^2+y*b^2+z*c^2) :
    3∣a ∧ 3∣b ∧ 3∣c := by
  obtain ⟨h₁,-,-,hz⟩ := hard_residues hn h
  have h₂ := (hard_residues hn (show y^3+z^3+x^3=n by linear_combination h)).1
  have h₁' : (x:ZMod 3)=y := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h₁
    simpa [sub_eq_zero] using hh
  have h₂' : (y:ZMod 3)=z := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h₂
    simpa [sub_eq_zero] using hh
  have hz' : (z:ZMod 3)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hl
  push_cast at hh
  rw [h₁',h₂',←mul_add,←mul_add] at hh
  have h₃ := (mul_eq_zero.mp hh).resolve_left hz'
  have test : ∀ A B C : ZMod 3, A^2+B^2+C^2=0 →
      A=0 ∧ B=0 ∧ C=0 ∨ A≠0 ∧ B≠0 ∧ C≠0 := by decide
  have h₄ := test a b c h₃
  simp only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd] at h₄
  rcases h₄ with h₄|h₄
  · exact h₄
  have h₉ : (a^3+b^3+c^3)%9=0 := Int.emod_eq_zero_of_dvd he
  rw [Int.add_emod,Int.add_emod] at h₉
  have ha := DyadicNorm.cubic a
  have hb := DyadicNorm.cubic b
  have hc := DyadicNorm.cubic c
  omega

theorem Contact.hard (h : Contact n D a b c x y z e f)
    (hn : Hard n) (hf : f≠0) (hc : IsCoprime e f)
    (h₀ : Reduced D a b c) : ¬3∣D := by
  intro hD
  have hl := h.linear hf hc (dvd_mul_of_dvd_right hD n)
  have h₉ : 9∣a^3+b^3+c^3 := by
    rw [h.source]
    exact dvd_mul_of_dvd_right (dvd_trans (by decide : (9:ℤ)∣3^3) (pow_dvd_pow_of_dvd hD _)) _
  obtain ⟨ha,hb,hc'⟩ := hard_axis hn h.target h₉ (hD.trans hl)
  exact (by decide : ¬(3:ℤ)∣1) (h₀ 3 hD ha hb hc')

theorem RationalJet.hard {U V W d : ℚ}
    (h : RationalJet n ((a:ℚ)/D) ((b:ℚ)/D) ((c:ℚ)/D) U V W d)
    (hn : Hard n) (hd : D≠0)
    (hx : (x:ℚ)=U+d*((a:ℚ)/D)) (hy : (y:ℚ)=V+d*((b:ℚ)/D))
    (hz : (z:ℚ)=W+d*((c:ℚ)/D)) (h₀ : Reduced D a b c) : ¬3∣D := by
  have he : d=(d.num:ℚ)/(d.den:ℤ) := by rw [Int.cast_natCast,d.num_div_den]
  rw [he] at h hx hy hz
  have hf : (d.den:ℤ)≠0 := by exact_mod_cast d.den_ne_zero
  exact (h.contact hd hf hx hy hz).hard hn hf d.isCoprime_num_den h₀

#print axioms hard_axis
#print axioms Contact.hard
#print axioms RationalJet.hard

end ThreeCubesResearch.ID.Translate
