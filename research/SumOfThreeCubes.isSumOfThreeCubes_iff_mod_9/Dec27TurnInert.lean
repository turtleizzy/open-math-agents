import Dec27TurnAll
import Dec27TurnForce

/-! Every inert prime appearing to exponent one is forced into the numerator
divisor if it is absent from the denominator. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

variable {l : ℕ} {d r s t p q f g w : ℤ}

theorem inert_square (hp : l.Prime) (hi : l%3=2) (he : (l:ℤ)∣J f g) :
    (l:ℤ)^2∣J f g := by
  let : Fact l.Prime := ⟨hp⟩
  have hx : (f:ZMod l)^2+f*g+g^2=0 := by
    simpa [J] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr he
  have eq : (f:ZMod l)=g := (InertPrimeCancellation.cube_bijective hi).injective
    (by linear_combination ((f:ZMod l)-g)*hx)
  have nt : (3:ZMod l)≠0 := by
    simpa using ResidualPadic.prime_ne_zero (p:=l) (q:=3) (by decide) (by omega)
  have zg : (g:ZMod l)=0 := by
    rw [eq] at hx
    by_contra hn
    apply mul_ne_zero nt (pow_ne_zero 2 hn)
    linear_combination hx
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd f l).mp (eq.trans zg)
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd g l).mp zg
  refine ⟨J a b,?_⟩
  rw [ha,hb]
  unfold J
  ring

theorem inert_into_p (hp : l.Prime) (hi : l%3=2) (hd : (l:ℤ)∣d) (hd' : ¬(l:ℤ)^2∣d)
    (hq : ¬(l:ℤ)∣q) (he : p*J f g=d*q^3) : (l:ℤ)∣p := by
  have P := Nat.prime_iff_prime_int.mp hp
  by_contra hn
  have hv : (l:ℤ)∣p*J f g := by rw [he];exact dvd_mul_of_dvd_left hd _
  have h2 := inert_square hp hi ((P.dvd_or_dvd hv).resolve_left hn)
  apply hd'
  exact (P.coprime_iff_not_dvd.mpr hq).pow_left.pow_right.dvd_of_dvd_mul_right
    (by rw [←he];exact dvd_mul_of_dvd_right h2 _)

theorem concentrated_inert (hp : l.Prime) (hi : l%3=2) (hb : l≤3000012)
    (hd : (l:ℤ)∣d) (hd' : ¬(l:ℤ)^2∣d) (hc : Concentrated s t)
    (h : IsCoprime p q) (ht : test d r s t p q f w) : (l:ℤ)∣p := by
  apply inert_into_p hp hi hd hd' _ ht.2.2.1
  intro he
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr (he.trans (ht.divisors h).2)
  obtain ⟨hs,ht'⟩ := hc l hp.pos hb
  let : Fact l.Prime := ⟨hp⟩
  simp [theta,J,V,hs,ht'] at e

#print axioms concentrated_inert
end ThreeCubesResearch.ReciprocalPlane.Turn
