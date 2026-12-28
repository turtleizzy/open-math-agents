import Dec27IDGeneralPolar
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A denominator factor fixes one coordinate of the source modulo its square. -/
namespace ThreeCubesResearch.ID.Translate

variable {n G D a b c u v w d e : ℤ}

def Reduced (D a b c : ℤ) : Prop :=
  ∀ g : ℤ, g∣D → g∣a → g∣b → g∣c → g∣1

theorem Jet.cycle (j : Jet n G D a b c u v w) : Jet n G D b c a v w u := by
  exact ⟨by linear_combination j.source,by linear_combination j.base,
    by linear_combination j.first,by linear_combination j.second⟩

theorem Reduced.cycle (h : Reduced D a b c) : Reduced D b c a := by
  exact fun g hg hb hc ha => h g hg ha hb hc

theorem Jet.remaining (j : Jet n G D a b c u v w) (hd : e∣D)
    (ha : e∣a) (hb : e∣b) : e∣c := by
  have h : e^3∣D^3*n-(a^3+b^3) :=
    dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) n)
      (dvd_add (pow_dvd_pow_of_dvd ha _) (pow_dvd_pow_of_dvd hb _))
  rw [show D^3*n-(a^3+b^3)=c^3 by linear_combination -j.source] at h
  exact (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3≠0)).mp h

theorem Jet.unit_pair (j : Jet n G D a b c u v w) (h : Reduced D a b c)
    (hd : e∣D) (ha : e∣a) : IsCoprime e (b*c) := by
  apply IsCoprime.mul_right
  · apply IsRelPrime.isCoprime
    intro g hg hb
    have hv := j.remaining (hg.trans hd) (hg.trans ha) hb
    exact isUnit_iff_dvd_one.mpr (h g (hg.trans hd) (hg.trans ha) hb hv)
  · apply IsRelPrime.isCoprime
    intro g hg hc
    have hv := j.cycle.cycle.remaining (hg.trans hd) hc (hg.trans ha)
    exact isUnit_iff_dvd_one.mpr (h g (hg.trans hd) (hg.trans ha) hv hc)

theorem Jet.center (j : Jet n G D a b c u v w) (hn : n≠0)
    (h : Reduced D a b c) (h₁ : n*(1-d)=27*G) (h₂ : D∣d)
    (hd : e∣D) (ha : e∣a) : e^2∣a-D*u := by
  have hc := j.unit_pair h hd ha
  apply (show IsCoprime (e^2) (b*c) from hc.pow_left).dvd_of_dvd_mul_right
  obtain ⟨k,hk⟩ := j.cubic_dvd hn h₁ h₂
  obtain ⟨l,hl⟩ := hd
  obtain ⟨m,hm⟩ := ha
  unfold mixed at hk
  rw [hm,hl] at hk ⊢
  refine ⟨e*l^3*k+l*m*(v*c+w*b)-3*l^2*(e*m*v*w+b*u*w+c*u*v),?_⟩
  linear_combination hk

theorem square_factor {x y A B m : ℤ} (h₁ : m∣A^3+B^3)
    (h₂ : m∣x*A^2+y*B^2) (hu : IsCoprime m A) : m∣x^3+y^3 := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  apply (show IsCoprime m (A^6) from hu.pow_right).dvd_of_dvd_mul_right
  refine ⟨b*((x*A^2)^2-x*A^2*(y*B^2)+(y*B^2)^2)+a*y^3*(A^3-B^3),?_⟩
  linear_combination ((x*A^2)^2-x*A^2*(y*B^2)+(y*B^2)^2)*hb +
    y^3*(A^3-B^3)*ha

#print axioms Jet.unit_pair
#print axioms Jet.center
#print axioms square_factor

end ThreeCubesResearch.ID.Translate
