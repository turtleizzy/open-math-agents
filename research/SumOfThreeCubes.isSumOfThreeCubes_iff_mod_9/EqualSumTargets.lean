import EqualSumApproximation
import FiniteDenominators

/-! Simultaneous integral and rational representations in every admissible target progression. -/
namespace ThreeCubesResearch.EqualSumTargets
open EqualSumTransfer EqualSumApproximation

/-- Both representations have the same coordinate sum after normalizing by d.
Their common-denominator representation is primitive at every prime of d. -/
def Paired (d n : ℤ) : Prop :=
  ∃ x y z X Y Z : ℤ, x^3+y^3+z^3=n ∧ X^3+Y^3+Z^3=d^3*n ∧
    X+Y+Z=d*(x+y+z) ∧ IsCoprime d X

theorem target_progression {d m : ℕ} (hd : d≠0) (hm : m≠0) (odd : IsCoprime (d:ℤ) 2)
    (n : ℤ) (good : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ k : ℤ, k≡n [ZMOD (m:ℤ)] ∧ Paired d k := by
  obtain ⟨D,_,⟨r,s,bez⟩,a,b,c,eq⟩ := FiniteDenominators.avoid n good m (Nat.pos_of_ne_zero hm)
  have unit : s*D≡1 [ZMOD (m:ℤ)] := Int.modEq_iff_dvd.mpr ⟨r,by linear_combination -bez⟩
  obtain ⟨x,y,z,X,Y,Z,hx,hy,hz,h,hs,hc⟩ := all_moduli hd hm odd (s*a) (s*b) (s*c)
  have e : (s*a)^3+(s*b)^3+(s*c)^3=(s*D)^3*n := by linear_combination -s^3*eq
  refine ⟨x^3+y^3+z^3,?_,x,y,z,X,Y,Z,rfl,h,hs,hc⟩
  calc
    x^3+y^3+z^3 ≡ (s*a)^3+(s*b)^3+(s*c)^3 [ZMOD (m:ℤ)] := ((hx.pow 3).add (hy.pow 3)).add (hz.pow 3)
    _ = (s*D)^3*n := e
    _ ≡ 1^3*n [ZMOD (m:ℤ)] := (unit.pow 3).mul_right n
    _ = n := by ring

/-- A prime can be forced to occur exactly once in the output. In particular
one can avoid all previously obtained rational cube classes. -/
theorem fresh_prime {d m : ℕ} (hd : d≠0) (hm : m≠0) (odd : IsCoprime (d:ℤ) 2)
    (n : ℤ) (good : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (B : ℕ) :
    ∃ k : ℤ, ∃ p : ℕ, p.Prime ∧ B<p ∧ k≡n [ZMOD (m:ℤ)] ∧
      (p:ℤ)∣k ∧ ¬(p:ℤ)^2∣k ∧ Paired d k := by
  obtain ⟨p,b,hp⟩ := Nat.exists_infinite_primes (B+9*m+2)
  have pc : p.Coprime (9*m) := hp.coprime_iff_not_dvd.mpr (fun e =>
    (by omega : ¬p≤9*m) (Nat.le_of_dvd (by positivity) e))
  have co : IsCoprime ((9*m:ℕ):ℤ) ((p:ℤ)^2) := by
    apply IsCoprime.pow_right
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using pc.symm
  obtain ⟨r,s,bez⟩ := co
  push_cast at bez
  let w := r*(9*(m:ℤ))*p+s*(p:ℤ)^2*n
  have wa : w≡n [ZMOD 9*(m:ℤ)] := Int.modEq_iff_dvd.mpr
    ⟨r*(n-p),by dsimp [w]; linear_combination -n*bez⟩
  have wb : w≡p [ZMOD (p:ℤ)^2] := Int.modEq_iff_dvd.mpr
    ⟨s*(p-n),by dsimp [w]; linear_combination -(p:ℤ)*bez⟩
  have wg : ¬(w≡4 [ZMOD 9] ∨ w≡5 [ZMOD 9]) := by
    have wn := wa.of_mul_right (m:ℤ)
    exact fun h => good (h.imp (wn.symm.trans ·) (wn.symm.trans ·))
  obtain ⟨k,hk,pair⟩ := target_progression hd (mul_ne_zero hm (pow_ne_zero _ hp.ne_zero)) odd w wg
  have h : k≡w [ZMOD (m:ℤ)*p^2] := by exact_mod_cast hk
  have km := (h.of_mul_right ((p:ℤ)^2)).trans (wa.of_mul_left 9)
  have kp := (h.of_mul_left (m:ℤ)).trans wb
  have kt : (p:ℤ)∣k := (kp.of_dvd (dvd_pow_self _ (by decide : 2≠0))).dvd_iff.mpr dvd_rfl
  have small : ¬(p:ℤ)^2∣(p:ℤ) := by
    intro dv
    have dn : p^2∣p := by exact_mod_cast dv
    have l := Nat.le_of_dvd hp.pos dn
    nlinarith [hp.two_le]
  exact ⟨k,p,hp,by omega,km,kt,fun e => small (kp.dvd_iff.mp e),pair⟩

#print axioms target_progression
#print axioms fresh_prime
end ThreeCubesResearch.EqualSumTargets
