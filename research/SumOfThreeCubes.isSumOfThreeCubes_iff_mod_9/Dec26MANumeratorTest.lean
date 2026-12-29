import Dec26MANumeratorReduce

/-! The reduced numerator and an unconditional bound on the common content
of q,w for primitive reciprocal slopes. -/
namespace ThreeCubesResearch.ReciprocalPlane.CommonNumerator
open Compression

variable {d D e g r a c p q f w s t x : ℤ}

theorem test_divisor (hd : d=e^3*D) (hD : CubeFree D) (hh : H a c d ≠ 0)
    (h : test d r (g*c) (g*a) p q f w) :
    w ∣ g*q*(e^2*a*c*phi d (norm d r (g*c) (g*a)) c (V r g a c)) := by
  obtain ⟨hc,ha,Z,hz⟩ := match_data h
  exact divisor hd hD h.2.1 hh (cancel_quadratic d r g a c) hc ha hz

theorem test_reduced (hd : d=e^3*D) (hD : CubeFree D) (hh : H a c d ≠ 0)
    (hg : g≠0) (h : test d r (g*c) (g*a) p q f w)
    (hst : IsCoprime s t) (hr : w*t=g*q*s) :
    s ∣ e^2*a*c*phi d (norm d r (g*c) (g*a)) c (V r g a c) := by
  obtain ⟨hc,ha,Z,hz⟩ := match_data h
  exact reduced hd hD h.2.1 hh (cancel_quadratic d r g a c) hc ha hz
    (mul_ne_zero hg h.1) hst hr

theorem common_content (hac : IsCoprime a c) (hdc : IsCoprime d c)
    (huv : IsCoprime (U d r g a c) (V r g a c))
    (hp : IsCoprime p q) (h : test d r (g*c) (g*a) p q f w)
    (hq : x∣q) (hw : x∣w) : x∣g^3 := by
  let u := U d r g a c
  let v := V r g a c
  have hpx : IsCoprime x p := hp.symm.of_isCoprime_of_dvd_left hq
  have hX := hq.trans h.2.2.2.2.1
  obtain ⟨hc,ha,_⟩ := match_data h
  have hf : x∣f := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp (by
    rw [show f^3=d*(c*(g*q))^3-w^3 by linear_combination hc]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq _) _) 3) _) (pow_dvd_pow_of_dvd hw 3))
  have hG : x∣f+p*H (g*a) (g*c) d := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp (by
    rw [show (f+p*H (g*a) (g*c) d)^3=d^2*(a*(g*q))^3-w^3 by linear_combination ha]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq _) _) 3) _) (pow_dvd_pow_of_dvd hw 3))
  have hau : x∣g^2*a*u := hpx.dvd_of_dvd_mul_left (by
    rw [show p*(g^2*a*u)=left (g*a) (U d r 1 (g*a) (g*c)) p f-f by unfold u U left; ring]
    exact dvd_sub hX hf)
  have hcv : x∣g^2*c*v := hpx.dvd_of_dvd_mul_left (by
    rw [show p*(g^2*c*v)=f+p*H (g*a) (g*c) d-left (g*a)
      (U d r 1 (g*a) (g*c)) p f by unfold v U V H left; ring]
    exact dvd_sub hG hX)
  have hprod : x∣g^2*a*c := by
    obtain ⟨i,j,hij⟩ := huv
    change i*u+j*v=1 at hij
    rw [show g^2*a*c=i*c*(g^2*a*u)+j*a*(g^2*c*v) by
      linear_combination -g^2*a*c*hij]
    exact dvd_add (dvd_mul_of_dvd_right hau _) (dvd_mul_of_dvd_right hcv _)
  have hA : x∣(d*a^3)*g^3 := by
    rw [show d*a^3*g^3=g^2*a*u+g^2*a*c*r by unfold u U; ring]
    exact dvd_add hau (dvd_mul_of_dvd_left hprod _)
  have hC : x∣c^3*g^3 := by
    rw [show c^3*g^3=g^2*a*c*r-g^2*c*v by unfold v V; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hprod _) hcv
  have hm : IsCoprime (d*a^3) (c^3) := hdc.pow_right.mul_left hac.pow
  obtain ⟨i,j,hij⟩ := hm
  rw [show g^3=i*(d*a^3*g^3)+j*(c^3*g^3) by linear_combination -g^3*hij]
  exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hC _)

theorem test_sharp (hd : d=e^3*D) (hD : CubeFree D) (hh : H a c d ≠ 0)
    (hac : IsCoprime a c) (hdc : IsCoprime d c)
    (huv : IsCoprime (U d r g a c) (V r g a c))
    (hp : IsCoprime p q) (h : test d r (g*c) (g*a) p q f w) :
    w ∣ g^4*e^2*a*c*phi d (norm d r (g*c) (g*a)) c (V r g a c) := by
  obtain ⟨i,j,x,hij,hq,hw⟩ := primitive_factor (s:=q) (t:=w) (Or.inl h.1)
  have hx : x≠0 := fun hz => h.1 (by rw [hq,hz,zero_mul])
  obtain ⟨k,hk⟩ := common_content hac hdc huv hp h ⟨j,hq⟩ ⟨i,hw⟩
  let M := e^2*a*c*phi d (norm d r (g*c) (g*a)) c (V r g a c)
  have hi : i ∣ g*M := by
    apply hij.dvd_of_dvd_mul_left
    apply Int.dvd_of_mul_dvd_mul_left hx
    have ht : w ∣ g*q*M := test_divisor hd hD hh h
    rw [hw,hq] at ht
    rwa [show x*(j*(g*M))=g*(x*j)*M by ring]
  obtain ⟨l,hl⟩ := hi
  refine ⟨k*l,?_⟩
  rw [show g^4*e^2*a*c*phi d (norm d r (g*c) (g*a)) c (V r g a c)=g^3*(g*M)
    by unfold M; ring, hk,hl,hw]
  ring

theorem primitive_test (hd : CubeFree d) (hh : H a c d ≠ 0)
    (hac : IsCoprime a c) (hdc : IsCoprime d c)
    (huv : IsCoprime (U d r 1 a c) (V r 1 a c))
    (hp : IsCoprime p q) (h : test d r c a p q f w) :
    IsCoprime w q ∧ w ∣ a*c*phi d (norm d r c a) c (V r 1 a c) := by
  have h' : test d r (1*c) (1*a) p q f w := by simpa using h
  constructor
  · by_contra bad
    obtain ⟨l,hl,hw,hq⟩ := DyadicNorm.common_prime bad
    have he := common_content hac hdc huv hp h' hq hw
    exact (Nat.prime_iff_prime_int.mp hl).not_isUnit (isUnit_of_dvd_one (by simpa using he))
  · simpa using test_sharp (e:=1) (by ring) hd hh hac hdc huv hp h'

#print axioms test_reduced
#print axioms common_content
#print axioms test_sharp
#print axioms primitive_test
end ThreeCubesResearch.ReciprocalPlane.CommonNumerator
