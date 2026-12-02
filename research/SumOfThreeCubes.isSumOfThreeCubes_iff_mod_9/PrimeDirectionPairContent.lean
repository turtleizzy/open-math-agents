import FixedSourceTangentQuartic
import InertResidualFactors

/-! Inert prime powers shared by two entries of a globally splitting
direction must divide the square of the remaining source entry. -/
namespace ThreeCubesResearch.PrimeDirectionPairContent
open FixedSourceTangentQuartic EisensteinResidual InertResidualFactors

theorem inert_norm {p : ℕ} (hp : p.Prime) (inert : p%3=2) (a b : ℤ) (e : ℕ)
    (dv : (p:ℤ)^e∣Q a b) : (p:ℤ)^e∣b^2 := by
  by_cases bn : b=0
  · simp [bn]
  let g : ℤ := b.gcd a
  let u := b/g
  let v := a/g
  have bu : u*g=b := Int.ediv_mul_cancel (Int.gcd_dvd_left b a)
  have av : v*g=a := Int.ediv_mul_cancel (Int.gcd_dvd_right b a)
  have cop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left bn)
  have hz : (p:ℤ)^e∣g^2*Q v u := by
    rw [←bu,←av] at dv
    convert dv using 1
    unfold Q
    ring
  have gg := (inert_coprime hp inert cop.symm).pow_left.dvd_of_dvd_mul_right hz
  rw [←bu,mul_pow]
  exact dvd_mul_of_dvd_right gg _

def disc (a b c x y z : ℤ) := 3*quartic a b c x y z

private theorem error (a b c x y z h : ℤ) :
    disc a b c (h*x) (h*y) z+3*(c*z^2)^2=h*(
      18*c*z^2*h*(a*x^2+b*y^2)+9*h^3*(a*x^2+b*y^2)^2-
      12*((a^2*x+b^2*y)*z^3+h^2*c^2*z*(x^3+y^3)+h^3*(a^2*x+b^2*y)*(x^3+y^3))) := by
  dsimp [disc,quartic,A,B,C]
  ring

private theorem norm_identity (S w : ℤ) : Q (S+w) (2*w)=S^2+3*w^2 := by unfold Q;ring

theorem odd_inert {p : ℕ} (hp : p.Prime) (inert : p%3=2) (odd : p≠2)
    (a b c x y z S : ℤ) (e : ℕ) (unit : ¬(p:ℤ)∣z)
    (square : S^2=disc a b c ((p:ℤ)^e*x) ((p:ℤ)^e*y) z) : (p:ℤ)^e∣c^2 := by
  have n : (p:ℤ)^e∣Q (S+c*z^2) (2*(c*z^2)) := by
    rw [norm_identity,square,error]
    exact dvd_mul_right _ _
  have dz := inert_norm hp inert _ _ e n
  have pr := Nat.prime_iff_prime_int.mp hp
  have p2 : ¬(p:ℤ)∣2 := by
    intro h
    exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h))
  have gcd : IsCoprime (p:ℤ) ((2*z^2)^2) :=
    ((pr.coprime_iff_not_dvd.mpr p2).mul_right (pr.coprime_iff_not_dvd.mpr unit).pow_right).pow_right
  have div : (p:ℤ)^e∣c^2*(2*z^2)^2 := (show (2*(c*z^2))^2=c^2*(2*z^2)^2 by ring) ▸ dz
  exact gcd.pow_left.dvd_of_dvd_mul_right div

theorem at_two (a b c x y z S : ℤ) (e : ℕ) (unit : ¬(2:ℤ)∣z)
    (square : S^2=disc a b c (2^e*x) (2^e*y) z) : (2:ℤ)^e∣c^2 := by
  cases e with
  | zero => simp
  | succ j =>
    let m := (2:ℤ)^j
    change S^2=disc a b c ((m*2)*x) ((m*2)*y) z at square
    have n : (2:ℤ)^(j+3)∣Q (S+c*z^2) (2*(c*z^2)) := by
      rw [norm_identity,square,error]
      let T := a*x^2+b*y^2
      let U := a^2*x+b^2*y
      let H := x^3+y^3
      refine ⟨9*c*z^2*m*T+18*m^3*T^2-3*(U*z^3+(m*2)^2*c^2*z*H+(m*2)^3*U*H),?_⟩
      rw [pow_add]
      dsimp [T,U,H,m];ring
    have dz := inert_norm Nat.prime_two (by decide) _ _ (j+3) n
    have dv : 2^(j+1)∣c^2*(z^2)^2 := by
      obtain ⟨s,hs⟩ := dz
      refine ⟨s,?_⟩
      rw [show j+3=(j+1)+2 by omega,pow_add] at hs
      apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
      linear_combination hs
    have cop : IsCoprime (2:ℤ) ((z^2)^2) :=
      (Int.prime_two.coprime_iff_not_dvd.mpr unit).pow_right.pow_right
    exact cop.pow_left.dvd_of_dvd_mul_right dv

#print axioms inert_norm
#print axioms odd_inert
#print axioms at_two
end ThreeCubesResearch.PrimeDirectionPairContent
