import FixedThirdLocal37
import Mathlib.Data.Nat.Factorization.Induction

/-! One denominator-37 cancellation, with integer scaling parameters,
reaches the target 114 in every residue ring. -/

namespace ThreeCubesResearch.FixedThirdApproximation37
open FixedThirdLocal37

def target (w v : ℤ) : ℤ := w^3+coeff*(37*v+3)^3

private def Reaches (M : ℕ) : Prop := ∃ w v : ℤ, target w v≡114 [ZMOD (M:ℤ)]

private theorem compatible {M : ℕ} {x y u v : ℤ}
    (hx : x≡u [ZMOD (M:ℤ)]) (hy : y≡v [ZMOD (M:ℤ)]) :
    target x y≡target u v [ZMOD (M:ℤ)] := by
  have h : 37*y+3≡37*v+3 [ZMOD (M:ℤ)] := (hy.mul_left 37).add_right 3
  exact (hx.pow 3).add ((h.pow 3).mul_left coeff)

private theorem prime_power {p e : ℕ} (hp : p.Prime) : Reaches (p^e) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,v,h⟩ := padic p
  let red : ℤ_[p] →+* ZMod (p^e) := PadicInt.toZModPow (p:=p) e
  let W := (red w).val
  let V := (red v).val
  have hw : (W:ZMod (p^e))=red w := ZMod.natCast_zmod_val _
  have hv : (V:ZMod (p^e))=red v := ZMod.natCast_zmod_val _
  refine ⟨W,V,(ZMod.intCast_eq_intCast_iff _ _ _).1 ?_⟩
  have H := congrArg red h
  simp only [map_add,map_mul,map_pow,map_intCast,map_ofNat] at H
  simpa [target,hw,hv] using H

private theorem crt {a b : ℕ} (cop : a.Coprime b) (x y : ℤ) :
    ∃ z : ℤ, z≡x [ZMOD (a:ℤ)] ∧ z≡y [ZMOD (b:ℤ)] := by
  have c : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.2 (by simpa using cop)
  obtain ⟨s,t,E⟩ := c
  exact ⟨x+s*a*(y-x),Int.modEq_iff_dvd.2 ⟨-s*(y-x),by ring⟩,
    Int.modEq_iff_dvd.2 ⟨t*(y-x),by linear_combination -(y-x)*E⟩⟩

private theorem reaches (M : ℕ) (hm : M≠0) : Reaches M := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,0,Int.modEq_iff_dvd.2 (by simp)⟩
  | prime_pow p e hp _ => exact prime_power hp
  | coprime a b ha hb cop aH bH =>
    obtain ⟨x,y,ea⟩ := aH (by omega)
    obtain ⟨u,v,eb⟩ := bH (by omega)
    obtain ⟨w,hx,hu⟩ := crt cop x u
    obtain ⟨t,hy,hv⟩ := crt cop y v
    have c : IsCoprime (a:ℤ) (b:ℤ) := Int.isCoprime_iff_nat_coprime.2 (by simpa using cop)
    refine ⟨w,t,Int.modEq_iff_dvd.2 ?_⟩
    rw [Nat.cast_mul]
    exact c.mul_dvd (Int.modEq_iff_dvd.1 ((compatible hx hy).trans ea))
      (Int.modEq_iff_dvd.1 ((compatible hu hv).trans eb))

theorem every_modulus (M : ℕ) (hm : M≠0) :
    ∃ n w k : ℤ, n≡114 [ZMOD (M:ℤ)] ∧ ¬37∣44684*k ∧
      (44684*k)^3+(5969*k)^3+(37*w)^3=37^3*n ∧
      (24260*k)^3+(-24259*k)^3+w^3=n := by
  obtain ⟨w,v,hw⟩ := reaches M hm
  let k := 37*v+3
  have I := identity k w
  exact ⟨target w v,w,k,hw,primitive v,I.1.trans (congrArg (fun t:ℤ=>37^3*t) I.2),I.2⟩

end ThreeCubesResearch.FixedThirdApproximation37
