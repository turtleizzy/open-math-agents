import Dec27IDGeneralPortion

/-! The common part of the individual denominators has a restricted
squareclass, even at numerator triples with no individually full denominator. -/
namespace ThreeCubesResearch.ID.Translate

variable {n D a b c x y z e f j r B : ℤ}

theorem Contact.pair (h : Contact n D a b c x y z e f) (h₀ : Reduced D a b c)
    (hd : r∣D) (ha : r∣a) : IsCoprime r b := by
  apply IsRelPrime.isCoprime
  intro g hg hb
  have hh : g^3∣n*D^3-(a^3+b^3) :=
    dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hg.trans hd) _) n)
      (dvd_add (pow_dvd_pow_of_dvd (hg.trans ha) _) (pow_dvd_pow_of_dvd hb _))
  rw [show n*D^3-(a^3+b^3)=c^3 by linear_combination -h.source] at hh
  have hc : g∣c := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3≠0)).mp hh
  exact isUnit_iff_dvd_one.mpr (h₀ g (hg.trans hd) (hg.trans ha) hb hc)

theorem Contact.content (h : Contact n D a b c x y z e f)
    (hf : f≠0) (hc : IsCoprime e f) (hj : n*D=f^2*j)
    (h₀ : Reduced D a b c) (hd : r∣D) (ha : r∣a*b*c) : r∣j := by
  obtain ⟨k,w,hk,hw,eq⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  obtain ⟨u,v,hu,hv,eq'⟩ := exists_dvd_and_dvd_of_dvd_mul hk
  rw [eq'] at eq
  have h₁ : u∣D := dvd_trans ⟨v*w,by rw [eq,mul_assoc]⟩ hd
  have h₂ : v∣D := dvd_trans ⟨u*w,by rw [eq];ring⟩ hd
  have h₃ : w∣D := dvd_trans ⟨u*v,by rw [eq];ring⟩ hd
  have h₄ := h.pair h₀ h₁ hu
  have h₅ := h.cycle.pair h₀.cycle h₂ hv
  have h₆ := h.cycle.cycle.pair h₀.cycle.cycle h₃ hw
  have h₇ := h₄.of_isCoprime_of_dvd_right hv
  have h₈ := h₅.of_isCoprime_of_dvd_right hw
  have h₉ := h₆.of_isCoprime_of_dvd_right hu
  rw [eq]
  exact (h₉.symm.mul_left h₈).mul_dvd
    (h₇.mul_dvd (h.portion hf hc hj h₁ hu h₄) (h.cycle.portion hf hc hj h₂ hv h₅))
    (h.cycle.cycle.portion hf hc hj h₃ hw h₆)

theorem Contact.common (h : Contact n D a b c x y z e f)
    (hn : n≠0) (hd : D≠0) (hf : f≠0) (hc : IsCoprime e f)
    (h₀ : Reduced D a b c) (hB : D=(Int.gcd D (a*b*c):ℤ)*B) :
    B∣3*f^2 ∧ f^2∣n*B := by
  let g : ℤ := Int.gcd D (a*b*c)
  have hg : g≠0 := by intro e;change D=g*B at hB;rw [e,zero_mul] at hB;exact hd hB
  obtain ⟨k,hk⟩ := h.product hn
  obtain ⟨m,hm⟩ := h.scalar hc
  obtain ⟨l,hl⟩ := h.content hf hc hm h₀ (Int.gcd_dvd_left D (a*b*c)) (Int.gcd_dvd_right ..)
  change m=g*l at hl
  change D=g*B at hB
  let u := Int.gcdA D (a*b*c)
  let v := Int.gcdB D (a*b*c)
  have hv : g=D*u+a*b*c*v := Int.gcd_eq_gcd_ab ..
  constructor
  · refine ⟨3*f^2*u+k*v,?_⟩
    apply mul_left_cancel₀ hg
    linear_combination 3*f^2*hv + v*hk + (3*f^2*u+k*v)*hB
  · refine ⟨l,?_⟩
    apply mul_left_cancel₀ hg
    linear_combination hm + f^2*hl - n*hB

#print axioms Contact.pair
#print axioms Contact.content
#print axioms Contact.common

end ThreeCubesResearch.ID.Translate
