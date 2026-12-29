import Dec26MANumeratorForm
import Dec26DyadicFactors

/-! Cancel the unnecessary prime powers from the auxiliary norm divisor. -/
namespace ThreeCubesResearch.ReciprocalPlane.CommonNumerator

def CubeFree (D : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬(p : ℤ)^3 ∣ D

variable {d D e m a c A C w u v n b Z : ℤ}

theorem coprime_coefficient (hd : CubeFree D) (h : IsCoprime w m)
    (hc : C^3+(a*w)^3=D*m^3) : IsCoprime w D := by
  by_contra bad
  obtain ⟨p,hp,hw,hD⟩ := DyadicNorm.common_prime bad
  have P := Nat.prime_iff_prime_int.mp hp
  have haw : (p:ℤ) ∣ a*w := dvd_mul_of_dvd_right hw _
  have hC : (p:ℤ) ∣ C := P.dvd_of_dvd_pow (n:=3) (by
    rw [show C^3=D*m^3-(a*w)^3 by linear_combination hc]
    exact dvd_sub (dvd_mul_of_dvd_left hD _) (dvd_pow haw (by decide : 3≠0)))
  apply hd p hp
  have hpm : IsCoprime (p:ℤ) m := h.of_isCoprime_of_dvd_left hw
  apply hpm.pow.dvd_of_dvd_mul_right (z:=m^3)
  rw [←hc]
  exact dvd_add (pow_dvd_pow_of_dvd hC 3) (pow_dvd_pow_of_dvd haw 3)

theorem cancel_common (hd : CubeFree D) (hw : w≠0)
    (hc : C^3+(a*w)^3=D*m^3) (ha : A^3+(c*w)^3=D^2*m^3)
    (L J P : ℤ) (he : D^2*m^3*P=w^3*L+J*A*C*w) :
    w ∣ m*P := by
  obtain ⟨x,y,g,hxy,hm,hw'⟩ := primitive_factor (s:=m) (t:=w) (Or.inr hw)
  have hg : g≠0 := fun hh => hw (by rw [hw',hh,zero_mul])
  subst m w
  obtain ⟨B,hB⟩ := (Int.pow_dvd_pow_iff (a:=g) (b:=A) (by decide : 3≠0)).mp
    ⟨D^2*y^3-(c*x)^3,by linear_combination ha⟩
  obtain ⟨F,hF⟩ := (Int.pow_dvd_pow_iff (a:=g) (b:=C) (by decide : 3≠0)).mp
    ⟨D*y^3-(a*x)^3,by linear_combination hc⟩
  subst A C
  have hx : IsCoprime x D := coprime_coefficient (C:=F) (a:=a) hd hxy (by
    apply mul_left_cancel₀ (pow_ne_zero 3 hg)
    linear_combination hc)
  have hP : x ∣ P := by
    apply (hx.pow_right.mul_right hxy.pow_right).dvd_of_dvd_mul_left (y:=D^2*y^3)
    refine ⟨x^2*L+J*B*F,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 hg)
    linear_combination he
  obtain ⟨t,ht⟩ := hP
  exact ⟨y*t,by rw [ht]; ring⟩

theorem divisor (hd : d=e^3*D) (hD : CubeFree D) (hw : w≠0)
    (hh : H a c d ≠ 0) (hu : u^3+d*v^3=n*H a c d)
    (hc : w^3+C^3=d*(c*b)^3) (ha : w^3+A^3=d^2*(a*b)^3)
    (hz : c^2*u*A+d*a^2*v*C = -H a c d*w*Z) :
    w ∣ b*(e^2*a*c*phi d n c v) := by
  have he := equation hh hu hc ha hz
  rw [show b*(e^2*a*c*phi d n c v)=(e^2*a*c*b)*phi d n c v by ring]
  apply cancel_common (a:=e*a) (c:=c) (A:=c*A) (C:=e*a*C) hD hw
    _ _ (n*c^6+d*v^3*(d*a^3+c^3)-H a c d^2*Z^3) (3*D*e^2*a*c*u*v*Z)
  · rw [hd] at he ⊢
    linear_combination he
  · rw [hd] at hc
    linear_combination (e*a)^3*hc
  · rw [hd] at ha
    linear_combination c^3*ha

theorem reduced (hd : d=e^3*D) (hD : CubeFree D) (hw : w≠0)
    (hh : H a c d ≠ 0) (hu : u^3+d*v^3=n*H a c d)
    (hc : w^3+C^3=d*(c*b)^3) (ha : w^3+A^3=d^2*(a*b)^3)
    (hz : c^2*u*A+d*a^2*v*C = -H a c d*w*Z)
    {s t : ℤ} (hb : b≠0) (hst : IsCoprime s t) (hr : w*t=b*s) :
    s ∣ e^2*a*c*phi d n c v := by
  obtain ⟨j,hj⟩ := divisor hd hD hw hh hu hc ha hz
  apply hst.dvd_of_dvd_mul_right
  refine ⟨j,?_⟩
  apply mul_left_cancel₀ hb
  linear_combination t*hj+j*hr

#print axioms coprime_coefficient
#print axioms cancel_common
#print axioms divisor
#print axioms reduced
end ThreeCubesResearch.ReciprocalPlane.CommonNumerator
