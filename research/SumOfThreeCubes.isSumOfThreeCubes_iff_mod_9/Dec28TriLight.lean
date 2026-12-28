import Dec28TriShares

/-! At least one of the other two quadratic forms has small overlap with H. -/
namespace ThreeCubesResearch.ThreeNorms

open Compress

variable {x y z s t H U V : ℤ}

def Light (H B : ℤ) := (Int.gcd B H : ℤ)^2 ≤ H

theorem one_light (h : Apart H U V) (ph : 0 < H) : Light H U ∨ Light H V := by
  let u : ℤ := Int.gcd U H
  let v : ℤ := Int.gcd V H
  have c : IsCoprime u v := by
    apply CRSplit.coprime_of_prime
    intro p hp pu pv
    exact h p hp (pu.trans (Int.gcd_dvd_right ..)) (pu.trans (Int.gcd_dvd_left ..))
      (pv.trans (Int.gcd_dvd_left ..))
  have q := Int.le_of_dvd ph (c.mul_dvd (Int.gcd_dvd_right ..) (Int.gcd_dvd_right ..))
  have pu : 0 ≤ u := by unfold u;positivity
  have pv : 0 ≤ v := by unfold v;positivity
  change u^2 ≤ H ∨ v^2 ≤ H
  rcases le_total u v with e|e
  · left; nlinarith only [q,mul_le_mul_of_nonneg_left e pu]
  · right; nlinarith only [q,mul_le_mul_of_nonneg_right e pv]

theorem shrink (h : Light H U) (ph : 0 < H) (lo : H ≤ 8*U)
    (small : 100*t^2 ≤ H) (dv : U ∣ t*H) : t=0 := by
  by_contra ht
  let g : ℤ := Int.gcd U H
  have a : g^2 ≤ H := h
  have f : 0 < g^2 := sq_pos_of_ne_zero fun e => by
    have d : g∣H := Int.gcd_dvd_right ..
    simp [e,ph.ne'] at d
  have r : U^2 ≤ t^2*g^2 := by
    apply Int.le_of_dvd (mul_pos (sq_pos_of_ne_zero ht) f)
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd (miss dv) _
  have b := mul_le_mul small a f.le ph.le
  have j := mul_self_le_mul_self ph.le lo
  nlinarith only [b,j,r,sq_pos_of_pos ph]

theorem choose_light (p : IsCoprime x y) (nh : Q x y = H) (ph : 0<H) (z : ℤ) :
    Light H (Q (-y) z) ∨ Light H (Q (-x) z) := by
  have pr : Primitive (-x) (-y) z := by
    intro r hp u v _
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (p.isUnit_of_dvd' (dvd_neg.mp u) (dvd_neg.mp v))
  have f := apart pr
  rw [show Q (-x) (-y)=H by rw [←nh];unfold Q;ring,
      show Q z (-x)=Q (-x) z by unfold Q;ring] at f
  exact one_light f ph

#print axioms choose_light
#print axioms shrink

end ThreeCubesResearch.ThreeNorms
