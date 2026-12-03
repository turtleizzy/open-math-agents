import TotalSumDivisorCharacters
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-! The integral modular invariant on a nonzero fixed-total plane. -/
namespace ThreeCubesResearch.IntegralJTotal
open Polynomial TotalSumDivisorCharacters

theorem modular_parameter {r : ℚ} (one : r≠1) (nine : 9*r≠1) :
    let t := 3*(9*r-1)/(1-r)
    110592*r^3/((1-r)^3*(9*r-1))=(t+3)^3*(t+27)/t ∧
    r*(t+27)=t+3 := by
  have a : 1-r≠0 := sub_ne_zero.mpr (Ne.symm one)
  have b : 9*r-1≠0 := sub_ne_zero.mpr nine
  dsimp
  constructor <;> field_simp <;> ring

/-- An integral invariant forces an integral parameter dividing 729. -/
theorem integral_parameter {j : ℤ} {t : ℚ} (eq : (j:ℚ)*t=(t+3)^3*(t+27)) :
    ∃ z : ℤ, t=z ∧ z∣729 := by
  let P : ℤ[X] := X^4+C 36*X^3+C 270*X^2+C (756-j)*X+C 729
  have mon : P.Monic := by dsimp [P]; monicity!
  have root : aeval t P=0 := by
    simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C]
    norm_num [Int.cast_sub]
    linear_combination -eq
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic mon root
  change t=(z:ℚ) at hz
  refine ⟨z,hz,j-z^3-36*z^2-270*z-756,?_⟩
  rw [hz] at eq
  have ie : j*z=(z+3)^3*(z+27) := by exact_mod_cast eq
  linear_combination -ie

private theorem miss {s n : ℤ} (ps : List ℤ) (pr : ∀ p∈ps, Prime p)
    (level : 3*(-ps.prod)=s^3-n)
    (test : (negativeProducts ps).all (fun (a,b,c) => decide (a+b+c≠2*s))=true) :
    ¬∃ x y z : ℤ, x+y+z=s ∧ x^3+y^3+z^3=n := by
  intro h
  obtain ⟨a,b,c,sm,prod⟩ := (RamifiedTotalSum.factor_iff n s _ level).mp h
  have mem := negativeProducts_complete ps pr a b c prod
  exact (of_decide_eq_true (List.all_eq_true.mp test (a,b,c) mem)) sm

private theorem factors_prime (ps : List ℤ)
    (sub : ∀ p∈ps, p=2 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=19) : ∀ p∈ps, Prime p := by
  intro p hp
  rcases sub p hp with rfl|rfl|rfl|rfl|rfl <;> norm_num [Int.prime_iff_natAbs_prime]

theorem no_one_at_8967 : ¬∃ x y z : ℤ, x+y+z=21 ∧ x^3+y^3+z^3=8967 := by
  rintro ⟨x,y,z,sm,eq⟩
  apply miss (s:= -21) (n:= -8967) [2,7,7] (factors_prime _ (by decide)) (by decide)
    (by decide)
  exact ⟨-x,-y,-z,by linarith,by linear_combination -eq⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem proper_divisors_at_61347 (e : ℤ) (he : e=1 ∨ e=5 ∨ e=19) :
    ¬∃ x y z : ℤ, x+y+z=39*e ∧ x^3+y^3+z^3=61347*e^3 := by
  rcases he with rfl|rfl|rfl
  · exact miss [2,2,13,13] (factors_prime _ (by decide)) (by decide) (by decide)
  · exact miss [2,2,13,13,5,5,5] (factors_prime _ (by decide)) (by decide) (by decide +kernel)
  · exact miss [2,2,13,13,19,19,19] (factors_prime _ (by decide)) (by decide) (by decide +kernel)

theorem attainable_marks :
    (0:ℤ)+1+2=3 ∧ (0:ℤ)^3+1^3+2^3=9 ∧
    (-1:ℤ)+2+2=3 ∧ (-1:ℤ)^3+2^3+2^3=15 ∧
    (-10:ℤ)+11+14=15 ∧ (-10:ℤ)^3+11^3+14^3=3075 ∧
    (-35:ℤ)+36+62=3*21 ∧ (-35:ℤ)^3+36^3+62^3=3^3*8967 ∧
    (-3154:ℤ)+3029+3830=95*39 ∧
      (-3154:ℤ)^3+3029^3+3830^3=95^3*61347 := by norm_num

end ThreeCubesResearch.IntegralJTotal
