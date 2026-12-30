import Dec30NXSolidBase

/-! Separating the part of an integer supported on a fixed modulus. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {a m : ℤ}

def Bound (m : ℤ) (k : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣m → ¬(p:ℤ)^(k+1)∣a

theorem Bound.split {k : ℕ} (h : Bound m k a) :
    ∃ z u : ℤ, a=z*u ∧ z∣m^k ∧ IsCoprime u m := by
  let z := (Int.gcd a (m^k):ℤ)
  obtain ⟨u,w⟩ := (show z∣a from Int.gcd_dvd_left _ _)
  refine ⟨z,u,w,Int.gcd_dvd_right _ _,?_⟩
  by_contra j
  obtain ⟨p,hp,r,t⟩ := DyadicNorm.common_prime j
  have step : ∀ l : ℕ, l≤k → (p:ℤ)^l∣z := by
    intro l v
    induction l with
    | zero => simp
    | succ l ih =>
      apply Int.dvd_coe_gcd
      · rw [w,pow_succ]
        exact mul_dvd_mul (ih (by omega)) r
      exact (pow_dvd_pow_of_dvd t _).trans (pow_dvd_pow _ v)
  apply h p hp t
  rw [w,pow_succ]
  exact mul_dvd_mul (step _ le_rfl) r

theorem strip (h : a≠0) (m : ℤ) :
    ∃ d : ℤ, d≠0 ∧ IsCoprime d m ∧ ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣m → (p:ℤ)∣a → (p:ℤ)∣d := by
  have b : Bound m a.natAbs a := by
    intro p hp _ w
    have t := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr w)
    rw [Int.natAbs_pow,Int.natAbs_natCast] at t
    exact lt_irrefl _ ((Nat.lt_two_pow_self (n:=a.natAbs+1)).trans_le
      (((Nat.pow_le_pow_left hp.two_le _).trans t).trans (by omega)))
  obtain ⟨z,u,e,f,r⟩ := b.split
  refine ⟨u,right_ne_zero_of_mul (e ▸ h),r,?_⟩
  intro p hp v y
  rw [e] at y
  have q := Nat.prime_iff_prime_int.mp hp
  exact (q.dvd_or_dvd y).resolve_left (fun x => v (q.dvd_of_dvd_pow (x.trans f)))

theorem steer (h : a≠0) (g : m≠0) (x : ℤ) :
    ∃ y : ℤ, x ≡ y [ZMOD m] ∧ y≠0 ∧
      ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣m → (p:ℤ)∣a → (1:ℤ) ≡ y [ZMOD p] := by
  obtain ⟨d,w,c,f⟩ := strip h m
  obtain ⟨u,i,j⟩ := crt c.symm x 1
  obtain ⟨y,b,e⟩ := avoid_zero (mul_ne_zero g w) u
  exact ⟨y,i.trans (b.of_dvd (dvd_mul_right _ _)),e,fun p hp v t =>
    (j.trans (b.of_dvd (dvd_mul_left _ _))).of_dvd (f p hp v t)⟩

#print axioms Bound.split
#print axioms steer

end Solid

end ThreeCubesResearch.NX
