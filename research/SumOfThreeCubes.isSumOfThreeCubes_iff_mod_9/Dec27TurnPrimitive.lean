import Dec27TurnPoint
import Dec26DyadicFactors

/-! The matching congruence forces primitive coordinates in the
Eisenstein norm for the full-divisor choice and a primitive slope. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

variable {d r s t q f w : ℤ}

theorem coprime_match (hd : d≠0) (hc : IsCoprime d q)
    (hst : IsCoprime t s) (huv : IsCoprime (U d r 1 t s) (V r 1 t s))
    (h : Point d r s t d q f w) :
    IsCoprime (-f) (f+d*H t s d) := by
  by_contra bad
  obtain ⟨p,hp,hf,hg⟩ := DyadicNorm.common_prime bad
  have P := Nat.prime_iff_prime_int.mp hp
  rw [dvd_neg] at hf
  obtain ⟨_,_,hk,_,hl,_⟩ := h
  have e := mul_left_cancel₀ hd hk
  have hq : (p:ℤ)∣q := P.dvd_of_dvd_pow (n:=3) (by
    rw [←e]
    exact dvd_add (dvd_add (dvd_pow hf (by decide : 2≠0))
      (dvd_mul_of_dvd_left hf _)) (dvd_pow hg (by decide : 2≠0)))
  have nd : ¬(p:ℤ)∣d := fun g => P.not_isUnit (hc.isUnit_of_dvd' g hq)
  have hH : (p:ℤ)∣H t s d :=
    (P.dvd_or_dvd ((dvd_add_right hf).mp hg)).resolve_left nd
  have hU : (p:ℤ)∣t*U d r 1 t s := by
    have he := (dvd_add_right hf).mp (hq.trans hl)
    rw [mul_assoc] at he
    exact (P.dvd_or_dvd he).resolve_left nd
  have nt : ¬(p:ℤ)∣t := by
    intro ht
    have ds : (p:ℤ)∣s^3 := by
      have e := dvd_sub (dvd_mul_of_dvd_right (dvd_pow ht (by decide : 3≠0)) d) hH
      unfold H at e
      rwa [sub_sub_cancel] at e
    exact P.not_isUnit (hst.isUnit_of_dvd' ht (P.dvd_of_dvd_pow ds))
  have ns : ¬(p:ℤ)∣s := by
    intro hs
    have h1 := dvd_add hH (dvd_pow hs (by decide : 3≠0))
    unfold H at h1
    rw [sub_add_cancel] at h1
    exact nt (P.dvd_of_dvd_pow ((P.dvd_or_dvd h1).resolve_left nd))
  have hx := align d r 1 t s
  rw [one_mul] at hx
  rw [←hx] at hH
  have hv := (P.dvd_or_dvd ((dvd_add_right hU).mp hH)).resolve_left ns
  exact P.not_isUnit (huv.isUnit_of_dvd' ((P.dvd_or_dvd hU).resolve_left nt) hv)

#print axioms coprime_match
end ThreeCubesResearch.ReciprocalPlane.Turn
