import QuarticTangentBasePrimes

/-! All four tangent cubics have a common double base point at primes of
a³+b³. A congruence lattice of index M can therefore remove M² from every
coordinate. We include the resulting binary-cubic discriminant identity. -/
namespace ThreeCubesResearch.QuarticTangentSquareLattice

open CubicPath CoprimeTangentTransfer

section Identities
variable {R : Type*} [CommRing R]

def firstDerivative (n a b c d s t : R) (i : Fin 4) : R :=
  3*(b^3-a^3)*s^2*(![a,b,c,d] : Point R) i -
    3*((2*a*b*s)*direction n a b c d s t i + tau n a b c d s t*direction n a b c d 1 0 i)

theorem double_value {n a b c d : R} (h : a^3+b^3+c^3=n*d^3) (i : Fin 4) :
    move n a b c d (a*c^2) (b^2*d) i = (a^3+b^3)^2*(b^3+c^3) *
      (![a*(b^3-c^3), b*(b^3+2*c^3), -c*(2*b^3+c^3), d*(b^3-c^3)] : Point R) i := by
  fin_cases i <;> simp [move,direction,tau,sigma]
  · linear_combination (-a*b^6*(a^3+b^3-c^3+d^3*n))*h
  · linear_combination (-b^4*(a^3*b^3+3*a^3*c^3+b^6+2*b^3*c^3+b^3*d^3*n))*h
  · linear_combination (b^3*c*(2*a^3*b^3+3*a^3*c^3+2*b^6+b^3*c^3+2*b^3*d^3*n))*h
  · linear_combination (-b^6*d*(a^3+b^3-c^3+d^3*n))*h

theorem double_derivative {n a b c d : R} (h : a^3+b^3+c^3=n*d^3) (i : Fin 4) :
    firstDerivative n a b c d (a*c^2) (b^2*d) i = (a^3+b^3) *
      (![-3*c*(a^3*c^3+b^6+b^3*c^3), 3*a^2*b*c*(b^3+2*c^3),
          -3*a^2*c^2*(2*b^3+c^3), -3*a^2*c^4*d] : Point R) i := by
  fin_cases i <;> simp [firstDerivative,direction,tau]
  · linear_combination (3*b^6*c)*h
  · linear_combination (-3*a^2*b^4*c)*h
  · linear_combination (6*a^2*b^3*c^2)*h
  · ring

private theorem hom (n a b c d k s t : R) (i : Fin 4) :
    move n a b c d (k*s) (k*t) i = k^3*move n a b c d s t i := by
  fin_cases i <;> simp [move,direction,tau,sigma] <;> ring

private theorem dhom (n a b c d k s t : R) (i : Fin 4) :
    firstDerivative n a b c d (k*s) (k*t) i = k^2*firstDerivative n a b c d s t i := by
  fin_cases i <;> simp [firstDerivative,direction,tau] <;> ring

private theorem taylor (n a b c d s t e : R) (i : Fin 4) :
    move n a b c d (s+e) t i =
      move n a b c d s t i + e*firstDerivative n a b c d s t i +
      e^2*((b^3-a^3)*(3*s+e)*(![a,b,c,d] : Point R) i -
        3*a*b*(direction n a b c d s t i+(2*s+e)*direction n a b c d 1 0 i)) := by
  fin_cases i <;> simp [move,firstDerivative,direction,tau,sigma] <;> ring

def disc (A B C D : R) :=
  B^2*C^2-4*A*C^3-4*B^3*D-27*A^2*D^2+18*A*B*C*D

theorem denominator_discriminant {n a b c d : R} (h : a^3+b^3+c^3=n*d^3) :
    disc (d*(b^3-a^3)) (-3*a*b*c^2) 0 (n*d*(n*d^3-2*c^3)) =
      27*n*d*(a^3+b^3)^2*(n*d^3-2*a^3)*(n*d^3-2*b^3)*(n*d^3-2*c^3) := by
  unfold disc
  linear_combination
    (54*d*n*(2*c^3-d^3*n)*(2*a^6*b^3-a^6*d^3*n+2*a^3*b^6-2*a^3*b^3*c^3-b^6*d^3*n))*h

/-- The coefficient change for F(Mx+ky,y). -/
theorem lattice_discriminant (A B C D M k : R) :
    disc (M^3*A) (M^2*(3*k*A+B)) (M*(3*k^2*A+2*k*B+C)) (A*k^3+B*k^2+C*k+D) =
      M^6*disc A B C D := by unfold disc; ring

theorem scalar_discriminant (A B C D M : R) :
    disc (M*A) (M*B) (M*C) (M*D) = M^4*disc A B C D := by unfold disc; ring

end Identities

/-- A single projective linear congruence modulo M removes its square from all
four integer coordinates, including the denominator, for every tangent direction. -/
theorem square_lattice {n a b c d M s t : ℤ} (h : a^3+b^3+c^3=n*d^3)
    (pair : M ∣ a^3+b^3) (unit : IsCoprime M (b^2*d))
    (ray : M ∣ (b^2*d)*s-(a*c^2)*t) (i : Fin 4) :
    M^2 ∣ move n a b c d s t i := by
  let u := a*c^2
  let v := b^2*d
  have hvalue : M^2 ∣ move n a b c d u v i := by
    rw [show move n a b c d u v i = _ from double_value h i]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pair 2) _) _
  have hder : M ∣ firstDerivative n a b c d u v i := by
    rw [show firstDerivative n a b c d u v i = _ from double_derivative h i]
    exact dvd_mul_of_dvd_left pair _
  obtain ⟨j,hj⟩ := ray
  have add : v*s=t*u+M*j := by dsimp [u,v]; linear_combination hj
  have htotal : M^2 ∣ move n a b c d (v*s) (v*t) i := by
    rw [add,mul_comm v t,taylor,hom,dhom]
    apply dvd_add
    · apply dvd_add
      · exact dvd_mul_of_dvd_right hvalue _
      · obtain ⟨b',eq⟩ := hder
        rw [eq]
        exact ⟨j*t^2*b',by ring⟩
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_right M j) 2) _
  rw [hom] at htotal
  exact (unit.pow_left (m:=2) |>.pow_right (n:=3)).dvd_of_dvd_mul_left htotal

/-- The lattice can be written (Mx+ky,y) for one fixed k. -/
theorem integral_lattice {n a b c d M : ℤ} (h : a^3+b^3+c^3=n*d^3)
    (pair : M ∣ a^3+b^3) (unit : IsCoprime M (b^2*d)) :
    ∃ k : ℤ, ∀ x y : ℤ, ∀ i, M^2 ∣ move n a b c d (M*x+k*y) y i := by
  obtain ⟨j,l,eq⟩ := unit
  refine ⟨l*(a*c^2),fun x y i => square_lattice h pair ⟨j,l,eq⟩ ?_ i⟩
  refine ⟨b^2*d*x-j*a*c^2*y,?_⟩
  linear_combination (a*c^2*y)*eq

#print axioms double_value
#print axioms square_lattice
#print axioms integral_lattice
#print axioms denominator_discriminant
end ThreeCubesResearch.QuarticTangentSquareLattice
