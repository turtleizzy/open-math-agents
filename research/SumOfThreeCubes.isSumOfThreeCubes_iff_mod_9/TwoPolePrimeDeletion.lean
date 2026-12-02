import FailureCoordinateFibers
import PolynomialDenominators

/-! An explicit removal of a denominator divisor congruent to one,
by moving the free parameter of a linear denominator factor. -/
namespace ThreeCubesResearch.TwoPolePrimeDeletion
open Polynomial SumOfThreeCubes

theorem remove_linear (F : Fin 3 → ℤ[X]) (n K a b t h g d : ℤ)
    (gn : g≠0) (hn : h≠0) (step : b*g ∣ h-1)
    (linear : h∣a+b*t) (width : K*(a+b*t)=g*h*d)
    (common : ∀ i,g∣(F i).eval t)
    (surface : ∀ v, (F 0).eval v ^3+(F 1).eval v ^3+(F 2).eval v ^3=
      n*(K*(a+b*v))^3) :
    ∃ v, g∣v-t ∧ K*(a+b*v)=g*d ∧ (∀ i,g∣(F i).eval v) ∧
      IsSumOfThreeCubes (n*d^3) := by
  obtain ⟨e,equ⟩ := step
  obtain ⟨l,hlin⟩ := linear
  let v := t-g*e*l
  have same : g∣v-t := ⟨-e*l,by unfold v;ring⟩
  have small : a+b*v=l := by
    unfold v
    linear_combination hlin+l*equ
  have den : K*(a+b*v)=g*d := by
    rw [small]
    apply mul_left_cancel₀ hn
    rw [hlin] at width
    linear_combination width
  have div (i) : g∣(F i).eval v := by
    have sub := same.trans (sub_dvd_eval_sub v t (F i))
    exact (dvd_sub_left (common i)).mp sub
  refine ⟨v,same,den,div,?_⟩
  obtain ⟨x,hx⟩ := div 0
  obtain ⟨y,hy⟩ := div 1
  obtain ⟨z,hz⟩ := div 2
  refine ⟨x,y,z,?_⟩
  have on := surface v
  rw [den,hx,hy,hz] at on
  apply mul_left_cancel₀ (pow_ne_zero 3 gn)
  linear_combination -on

/-- The prime can have exponent one even when the rest of the denominator
contains higher powers. The fixed content bound R gives a single
progression of primes for every primitive parameter pair in the chart. -/
theorem remove_prime (F : Fin 3 → ℤ[X]) (n c u a b t R g d p : ℤ) (m : ℕ)
    (hp : Prime p) (pc : ¬p∣c) (pg : ¬p∣g) (pd : ¬p∣d) (gn : g≠0)
    (cap : g∣R) (progression : b*R∣p-1)
    (width : c*u^(m+2)*(a+b*t)=g*p*d) (common : ∀ i,g∣(F i).eval t)
    (surface : ∀ v, (F 0).eval v ^3+(F 1).eval v ^3+(F 2).eval v ^3=
      n*(c*u^(m+2)*(a+b*v))^3) :
    ∃ v, g∣v-t ∧ c*u^(m+2)*(a+b*v)=g*d ∧ (∀ i,g∣(F i).eval v) ∧
      IsSumOfThreeCubes (n*d^3) := by
  have pu : ¬p∣u := by
    rintro ⟨z,hz⟩
    have two : p^2∣c*u^(m+2)*(a+b*t) := by
      refine ⟨c*u^m*z^2*(a+b*t),?_⟩
      rw [pow_add,show u^2=(p*z)^2 from by rw [hz]]
      ring
    rw [width] at two
    obtain ⟨w,hw⟩ := two
    have div : p∣g*d := ⟨w, mul_left_cancel₀ hp.ne_zero (by linear_combination hw)⟩
    exact (hp.dvd_mul.mp div).elim pg pd
  have whole : p∣c*u^(m+2)*(a+b*t) := ⟨g*d,by rw [width];ring⟩
  have linear : p∣a+b*t := by
    rcases hp.dvd_mul.mp whole with left|right
    · exact False.elim ((hp.dvd_mul.mp left).elim pc (fun pow => pu (hp.dvd_of_dvd_pow pow)))
    · exact right
  exact remove_linear F n (c*u^(m+2)) a b t p g d gn hp.ne_zero
    ((mul_dvd_mul_left b cap).trans progression) linear width common surface

#print axioms remove_linear
#print axioms remove_prime
end ThreeCubesResearch.TwoPolePrimeDeletion
