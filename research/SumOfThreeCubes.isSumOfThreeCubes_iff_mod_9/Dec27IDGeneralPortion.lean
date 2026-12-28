import Dec27IDGeneralRational
import Dec27IDGeneralAxis

/-! If a common denominator part of the numerator triple is concentrated
on one coordinate, that part divides the auxiliary quotient. -/
namespace ThreeCubesResearch.ID.Translate

variable {n D a b c x y z e f j r : ℤ}

theorem Contact.coefficients (h : Contact n D a b c x y z e f)
    (hf : f≠0) (hj : n*D=f^2*j) :
    3*(x*a^2+y*b^2+z*c^2)=D*f*j*(f+2*e) ∧
      3*(x^2*a+y^2*b+z^2*c)=j*(f^2+e*f+e^2) := by
  constructor
  · apply mul_left_cancel₀ hf
    linear_combination h.first + D*(f+2*e)*hj
  · apply mul_left_cancel₀ (pow_ne_zero 2 hf)
    linear_combination h.second + (f^2+e*f+e^2)*hj

theorem Contact.linear (h : Contact n D a b c x y z e f)
    (hf : f≠0) (hc : IsCoprime e f) (h₃ : 3∣n*D) : D∣x*a^2+y*b^2+z*c^2 := by
  obtain ⟨k,hk⟩ := h.scalar hc
  rw [hk] at h₃
  have he : 3∣f*k := by
    rcases Int.prime_three.dvd_or_dvd h₃ with ha|ha
    · exact dvd_mul_of_dvd_left (Int.prime_three.dvd_of_dvd_pow ha) _
    · exact dvd_mul_of_dvd_right ha _
  obtain ⟨w,hw⟩ := he
  refine ⟨w*(f+2*e),?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination (h.coefficients hf hk).1 + D*(f+2*e)*hw

theorem opposite (ha : r∣3*(y*b^2+z*c^2)) (hb : r∣b^3+c^3)
    (hu : IsCoprime r b) : r∣3*(y^2*b+z^2*c) := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hb
  apply (show IsCoprime r (b^4) from hu.pow_right).dvd_of_dvd_mul_right
  refine ⟨b*v*(y*b^2-z*c^2)+3*w*z^2*b*c,?_⟩
  linear_combination b*(y*b^2-z*c^2)*hv + 3*z^2*b*c*hw

theorem Contact.portion (h : Contact n D a b c x y z e f) (hf : f≠0)
    (hc : IsCoprime e f) (hj : n*D=f^2*j) (hd : r∣D) (ha : r∣a)
    (hu : IsCoprime r b) : r∣j := by
  obtain ⟨h₁,h₂⟩ := h.coefficients hf hj
  have h₃ : r∣3*(y*b^2+z*c^2) := by
    rw [show 3*(y*b^2+z*c^2)=D*(f*j*(f+2*e))-a*(3*x*a) by linear_combination h₁]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left ha _)
  have h₄ : r∣b^3+c^3 := by
    rw [show b^3+c^3=D*(n*D^2)-a*a^2 by linear_combination h.source]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left ha _)
  have h₅ : r∣j*(f^2+e*f+e^2) := by
    rw [show j*(f^2+e*f+e^2)=a*(3*x^2)+3*(y^2*b+z^2*c) by linear_combination -h₂]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (opposite h₃ h₄ hu)
  have h₆ : r∣f^2*j := by rw [←hj];exact dvd_mul_of_dvd_right hd n
  have h' : IsCoprime f (f^2+e*f+e^2) := by
    rw [show f^2+e*f+e^2=e^2+f*(f+e) by ring]
    exact hc.symm.pow_right.add_mul_left_right _
  obtain ⟨u,v,he⟩ := (show IsCoprime (f^2) (f^2+e*f+e^2) from h'.pow_left)
  rw [show j=u*(f^2*j)+v*(j*(f^2+e*f+e^2)) by linear_combination -j*he]
  exact dvd_add (dvd_mul_of_dvd_right h₆ _) (dvd_mul_of_dvd_right h₅ _)

theorem Contact.cycle (h : Contact n D a b c x y z e f) : Contact n D b c a y z x e f := by
  exact ⟨by linear_combination h.source,by linear_combination h.target,
    by linear_combination h.first,by linear_combination h.second⟩

#print axioms Contact.coefficients
#print axioms Contact.linear
#print axioms opposite
#print axioms Contact.portion

end ThreeCubesResearch.ID.Translate
