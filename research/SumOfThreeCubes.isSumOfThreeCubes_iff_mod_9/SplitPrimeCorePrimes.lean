import SplitPrimeCancellation
import PrimeDenominatorClasses
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! The denominator-37 cancellation produces unbounded prime forbidden cores
if one supplies the translated binary cubic prime-values theorem. -/

namespace ThreeCubesResearch.SplitPrimeCorePrimes
open SumOfThreeCubes PrimeDenominatorForms PrimeDenominatorClasses SplitPrimeCancellation Polynomial

private theorem irreducible_form : Irreducible (polynomial 1 110 (-1044) 2430) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (polynomial 1 110 (-1044) 2430).natDegree=3 by unfold polynomial; compute_degree!]; decide
  intro r h
  let F : ℤ[X] := X^3+C 110*X^2-C 1044*X+C 2430
  have root : F.aeval r=0 := by
    simp [IsRoot,polynomial] at h
    simp only [F,map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]; linear_combination h
  obtain ⟨a,ha,_⟩ := exists_integer_of_is_root_of_monic (show F.Monic by dsimp [F]; monicity!) root
  change r=(a:ℚ) at ha
  rw [ha] at root
  have z : a^3+110*a^2-1044*a+2430=0 := by
    have er : (a:ℚ)^3+110*(a:ℚ)^2-1044*(a:ℚ)+2430=0 := by simpa only [F,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat] using root
    exact_mod_cast er
  have tab : ∀ t : ZMod 23, t^3+110*t^2-1044*t+2430≠0 := by decide +kernel
  exact tab a (by exact_mod_cast congrArg (Int.castRingHom (ZMod 23)) z)

/-- For arbitrarily large primes in either forbidden residue class, this supplies a witness of
H1 at denominator 37 and an explicit cancellation with `37∤x+y`. -/
theorem prime_cores (analytic : TranslatedPrimeValues) (ε : ℤ) (sign : ε^2=1) (bound : ℕ) :
    ∃ (m : ℕ) (x y z : ℤ), m.Prime ∧ bound < m ∧ (m:ℤ) ≡ 5*ε [ZMOD 9] ∧ ¬37∣x+y ∧ 37∣z ∧
      37^3*(27*(m:ℤ))=x^3+y^3+z^3 ∧ IsSumOfThreeCubes (27*(m:ℤ)) := by
  let F := form 1 110 (-1044) 2430
  have nf (q : ℕ) (hq : q.Prime) : ∃ i j : ℤ, ¬(q:ℤ)∣F (-17*ε+333*i) (2*ε+333*j) := by
    by_cases h : (q:ℤ)∣F (-17*ε) (2*ε)
    · refine ⟨ε,0,?_⟩; intro h'
      have hcop : IsCoprime (F (-17*ε) (2*ε)) (F (-17*ε+333*ε) (2*ε+333*0)) := by
        apply Int.isCoprime_iff_gcd_eq_one.2; rcases sq_eq_one_iff.mp sign with rfl|rfl <;> decide
      exact (Int.prime_iff_natAbs_prime.2 (by simpa using hq) : Prime (q:ℤ)).not_isUnit (hcop.isUnit_of_dvd' h h')
    exact ⟨0,0,by simpa using h⟩
  obtain ⟨m,a,b,mp,high,hm⟩ := analytic 1 110 (-1044) 2430 one_ne_zero isCoprime_one_left irreducible_form
    333 (-17*ε) (2*ε) (by decide) (by exact nf) bound
  let v := 17*ε-333*a
  let w := 2*ε+333*b
  let u := 3*v+9*w
  let x := 181*u-252*v
  let y := 252*u-71*v
  let z := -37*(7*u-2*v)
  have g : (m:ℤ)= -v^3+110*v^2*w+1044*v*w^2+2430*w^3 := by
    dsimp [v,w]; unfold form at hm; push_cast at hm; linear_combination -hm
  have eqn : 37^3*(27*(m:ℤ))=x^3+y^3+z^3 := by rw [g]; dsimp [x,y,z,u]; ring
  have five : (m:ZMod 9)=5*(ε:ZMod 9) := by
    have e := congrArg (Int.castRingHom (ZMod 9)) g
    dsimp [v,w] at e
    push_cast at e
    have z : (333:ZMod 9)=0 := by decide
    rw [z] at e
    apply e.trans
    simp only [zero_mul,add_zero,sub_zero]
    rcases sq_eq_one_iff.mp sign with rfl|rfl <;> decide
  have mod9 : (m:ℤ) ≡ 5*ε [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ 9).1 (by push_cast; exact five)
  exact ⟨m,x,y,z,mp,high,mod9,by dsimp [x,y,u,v,w]; rcases sq_eq_one_iff.mp sign with rfl|rfl <;> omega,
    ⟨-(7*u-2*v),by dsimp [z]; ring⟩,eqn,cancel_37 u v (27*(m:ℤ)) eqn⟩

end ThreeCubesResearch.SplitPrimeCorePrimes
