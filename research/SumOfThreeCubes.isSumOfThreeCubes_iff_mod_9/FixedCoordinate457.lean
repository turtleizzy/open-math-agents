import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Algebra and finite-group data for the rank-one fiber at z = −7. -/
namespace ThreeCubesResearch.FixedCoordinate457

theorem quotient {K : Type*} [CommRing K] {x y d : K} (h : x^3+y^3=d) :
    (-x^3)^2+d*(-x^3)=(-x*y)^3 := by rw [←h]; ring

theorem seed : (31:ℤ)^3+41^3=457*6^3 ∧ (457:ℤ)+(-7)^3=114 := by decide

/-- Denominators of multiples detect a generator as soon as two multiples
have coprime denominators. The elliptic formal group supplies divisibility. -/
theorem cyclic_unit_denominator {G : Type*} [AddGroup G] (den : G → ℕ)
    (div : ∀ (g : G) (m : ℤ), den g ∣ den (m • g))
    (g : G) {a b : ℤ} (cop : Nat.Coprime (den (a • g)) (den (b • g))) :
    den g=1 := by
  exact Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd (div g a) (div g b))

/-- If a coprime multiple specializes to the identity, so does its generator,
provided the order of that reduction divides the second integer. -/
theorem local_generator {G : Type*} [AddCommGroup G] {g : G}
    {k m : ℤ} (cop : IsCoprime k m) (hk : k • g=0) (hm : m • g=0) : g=0 := by
  obtain ⟨a,b,bez⟩ := cop
  calc g = (1:ℤ) • g := by simp
       _ = (a*k+b*m) • g := by rw [bez]
       _ = 0 := by simp [add_zsmul,mul_zsmul,hk,hm]

abbrev F := ZMod 23
private instance : Fact (Nat.Prime 23) := ⟨by decide⟩
private def double (P : F×F) : F×F :=
  let s := 3*P.1^2/(2*P.2+457)
  let x := s^2-2*P.1
  (x,s*(P.1-x)-P.2-457)

private def add (P Q : F×F) : F×F :=
  let s := (Q.2-P.2)/(Q.1-P.1)
  let x := s^2-P.1-Q.1
  (x,s*(P.1-x)-P.2-457)

theorem mod_23 :
    let P : F×F := (-1271/36,-29791/216)
    let Q := double P
    let R := double Q
    let S := double R
    P=(19,7) ∧ Q=(1,16) ∧ R=(4,20) ∧ S=(0,0) ∧ add R S=(21,13) ∧
    2*P.2+457≠0 ∧ 2*Q.2+457≠0 ∧ 2*R.2+457≠0 ∧ R.1≠S.1 ∧
    ((Finset.univ : Finset (F×F)).filter fun T => T.2^2+457*T.2=T.1^3).card=23 := by
  decide +kernel

theorem mod_2 : ∀ x y : ZMod 2, y^2+457*y=x^3 → x=0 := by decide

theorem mod_3 : ∀ x y : ZMod 3, y^2+457*y=x^3 →
    x=0 ∨ (x=2 ∧ y=1) := by decide

end ThreeCubesResearch.FixedCoordinate457
