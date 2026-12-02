import MidpointUniversalLocal

/-! Tangent-polars and the prime-divisibility obstruction for integral
ordinary triples on a line with a simple prime in its leading coefficient. -/
namespace ThreeCubesResearch.MidpointIntegralPrimeFiber
open MidpointPrimeDirections

theorem two_polars {K : Type*} [Field K] (a b c x y z : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (fermat : a^3+b^3+c^3=0) (lin : a^2*x+b^2*y+c^2*z=0)
    (sq : a*x^2+b*y^2+c*z^2=0) :
    x=(z/c)*a ∧ y=(z/c)*b ∧ z=(z/c)*c := by
  let u := c*x-a*z
  let v := c*y-b*z
  have l : a^2*u+b^2*v=0 := by
    dsimp [u,v]; linear_combination c*lin-z*fermat
  have k : a*u^2+b*v^2=0 := by
    dsimp [u,v]; linear_combination c^2*sq-2*c*z*lin+z^2*fermat
  have eq : a*c^3*u^2=0 := by
    linear_combination a*u^2*fermat-b^3*k+(b^2*v-a^2*u)*l
  have hu : u=0 := by
    by_contra nz
    exact (mul_ne_zero (mul_ne_zero ha (pow_ne_zero 3 hc)) (pow_ne_zero 2 nz)) eq
  have hv : v=0 := by
    rw [hu] at l
    simpa [pow_ne_zero 2 hb, hb] using l
  dsimp [u] at hu
  dsimp [v] at hv
  constructor
  · field_simp; linear_combination hu
  constructor
  · field_simp; linear_combination hv
  · field_simp

theorem integral_line_mod_prime {K : Type*} [Field K] (a b c x y z h s : K)
    (three : (3:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (fermat : cubes a b c=0)
    (sum : 3*(a^2*x+b^2*y+c^2*z)+(s+h)*cubes a b c=0)
    (mid : 3*(a*x^2+b*y^2+c*z^2)+3*h*(a^2*x+b^2*y+c^2*z)+h^2*cubes a b c=0) :
    ∃ r, x=r*a ∧ y=r*b ∧ z=r*c ∧ cubes x y z=0 := by
  rw [fermat] at sum mid
  have l : a^2*x+b^2*y+c^2*z=0 := by simpa [three] using sum
  have k : a*x^2+b*y^2+c*z^2=0 := by simpa [l,three] using mid
  obtain ⟨hx,hy,hz⟩ := two_polars a b c x y z ha hb hc fermat l k
  refine ⟨z/c,hx,hy,hz,?_⟩
  calc
    cubes x y z = cubes ((z/c)*a) ((z/c)*b) ((z/c)*c) := by
      calc
        _ = cubes ((z/c)*a) y z := congrArg (fun i => cubes i y z) hx
        _ = cubes ((z/c)*a) ((z/c)*b) z := congrArg (fun j => cubes ((z/c)*a) j z) hy
        _ = _ := congrArg (fun k => cubes ((z/c)*a) ((z/c)*b) k) hz
    _ = (z/c)^3*cubes a b c := by dsimp [cubes]; ring
    _ = 0 := by rw [fermat,mul_zero]

theorem evaluate_translated {K : Type*} [CommRing K] (a b c x y z r p g n h s : K)
    (factorization : ∀ t : K,
      cubes ((r+t)*a+p*x) ((r+t)*b+p*y) ((r+t)*c+p*z)-n=p*g*t*(t-h)*(t-s)) :
    p^3*cubes x y z-n=p*g*(-r)*(-r-h)*(-r-s) := by
  have atRoot := factorization (-r)
  dsimp [cubes] at *
  linear_combination atRoot

theorem at_least_one_zero {K : Type*} [Field K] (g r h s : K) (unit : g ≠ 0)
    (prod : g*(-r)*(-r-h)*(-r-s)=0) :
    r=0 ∨ r+h=0 ∨ r+s=0 := by
  by_contra! hno
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero unit (neg_ne_zero.mpr hno.1))
    (show -r-h≠0 by intro eq; apply hno.2.1; linear_combination -eq))
    (show -r-s≠0 by intro eq; apply hno.2.2; linear_combination -eq)) prod

theorem normalized_unit_polynomial {K : Type*} [Field K] (g x y z : K)
    (nonzero : x*y*z ≠ 0) (recip : 1/x+1/y+1/z=0) (t : K) :
    g*(t-x)*(t-y)*(t-z)=g*t^3-g*(x+y+z)*t^2-g*x*y*z := by
  have hx : x≠0 := fun h => nonzero (by rw [h];ring)
  have hy : y≠0 := fun h => nonzero (by rw [h];ring)
  have hz : z≠0 := fun h => nonzero (by rw [h];ring)
  field_simp at recip
  linear_combination g*t*recip

#print axioms two_polars
#print axioms integral_line_mod_prime
#print axioms evaluate_translated
#print axioms at_least_one_zero
#print axioms normalized_unit_polynomial
end ThreeCubesResearch.MidpointIntegralPrimeFiber
