import Dec30IXJetIdentity

/-! The quadratic determinant and the change between an incoming and outgoing frame. -/
namespace ThreeCubesResearch.IX.Transfer

open ThreeCubesResearch.IX.Jet

set_option maxHeartbeats 1000000

section

variable {K : Type*} [CommRing K]

/-- The quadratic resultant transforms by the square of the determinant. -/
theorem composition (a b c d e x y u v : K) :
    result (a*x^2+b*x*u+c*u^2)
      (2*a*x*y+b*(x*v+y*u)+2*c*u*v)
      (a*y^2+b*y*v+c*v^2) (d*x+e*u) (d*y+e*v) =
      (x*v-y*u)^2*result a b c d e := by
  unfold result
  ring

/-- An exact integer obtained from the left curvature and the right
tangent. The identity holds after passing to any commutative ring. -/
theorem bracket (a b c d e b' d' e' P l Q M N g k : K)
    (hm : a=M*d) (hn : b=M*e+N*d) (hk : k=g*M)
    (ht : b'=P*M*e'+(l*M+Q*N)*d') :
    Q*g*d'*result a b c d e =
      d^2*(Q*g*d'*c-g*e*b'+P*k*e*e'+l*k*e*d') := by
  rw [curve _ _ _ _ _ _ _ hm hn,ht,hk]
  ring

end

theorem transportUnit {p x y u d e : ℤ} (pp : Prime p)
    (px : p ∣ x) (pd : p ∣ d) (pe : ¬ p ∣ e)
    (pu : ¬ p ∣ x*y+u) (a : ℤ) : ¬ p ∣ d*a+e*u := by
  intro h
  have t : p ∣ e*u := (dvd_add_right (dvd_mul_of_dvd_left pd a)).mp h
  have b := (pp.dvd_or_dvd t).resolve_left pe
  exact pu (dvd_add (dvd_mul_of_dvd_left px y) b)

/-- The first vector of the incoming basis is zero modulo p in the
horizontal coordinate. A later outgoing vector is a unit there. -/
theorem propagate {p x y a b d e : ℤ} (pp : Prime p)
    (px : p ∣ x) (pd : p ∣ d) (pe : ¬ p ∣ e)
    (pu : ¬ p ∣ x*a+y*b) : ¬ p ∣ d*a+e*b := by
  have h : ¬ p ∣ x*a+b := by
    intro t
    have pb := (dvd_add_right (dvd_mul_of_dvd_left px a)).mp t
    exact pu (dvd_add (dvd_mul_of_dvd_left px a) (dvd_mul_of_dvd_right pb y))
  exact transportUnit pp px pd pe h a

#print axioms composition
#print axioms bracket
#print axioms propagate

end ThreeCubesResearch.IX.Transfer
