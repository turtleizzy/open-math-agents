import PrescribedBoundaryPolar

/-! Polynomial identities controlling a full affine lattice coset on a
fixed nonzero residue level of the sum of three cubes. -/
namespace ThreeCubesResearch.AffineCongruenceLattice

abbrev Vec (R : Type*) := Fin 3 → R

def F {R : Type*} [CommRing R] (u : Vec R) := u 0^3+u 1^3+u 2^3
def polar {R : Type*} [CommRing R] (a b : Vec R) := a 0^2*b 0+a 1^2*b 1+a 2^2*b 2
def step {R : Type*} [CommRing R] (a b : Vec R) (t : R) : Vec R := fun i => a i+t*b i

theorem coefficients {R : Type*} [CommRing R] (a b : Vec R) (t : R) :
    F (step a b t)=F a+3*t*polar a b+3*t^2*polar b a+t^3*F b := by
  dsimp [F,step,polar]; ring

/-- Four evaluations suffice over any ring in which 2 and 3 are units. -/
theorem separate {K : Type*} [CommRing K] [Invertible (2:K)] [Invertible (3:K)]
    (a b : Vec K) (h : ∀t:K, F (step a b t)=F a) :
    polar a b=0 ∧ polar b a=0 ∧ F b=0 := by
  have pos := (coefficients a b 1).symm.trans (h 1)
  have neg := (coefficients a b (-1)).symm.trans (h (-1))
  have two := (coefficients a b 2).symm.trans (h 2)
  have unit6 : IsUnit (6:K) := by
    rw [show (6:K)=2*3 by norm_num]; exact (isUnit_of_invertible _).mul (isUnit_of_invertible _)
  have quad : 6*polar b a=0 := by linear_combination pos+neg
  have cube : 6*F b=0 := by linear_combination two-3*pos-neg
  have cancel {x y : K} (u : IsUnit x) (hxy : x*y=0) : y=0 := by
    obtain ⟨v,hv⟩ := u
    rw [←hv] at hxy
    simpa [←mul_assoc] using congrArg (fun t : K => (↑v⁻¹:K)*t) hxy
  have q0 := cancel unit6 quad
  have c0 := cancel unit6 cube
  have lin : 3*polar a b=0 := by linear_combination pos-3*q0-c0
  exact ⟨cancel (isUnit_of_invertible (3:K)) lin,q0,c0⟩

/-- A repeated boundary root of the tangent binary cubic cannot vanish
on the polar quadratic of a point of nonzero affine level. -/
theorem repeated_polar {R : Type*} [CommRing R] (a u : Vec R) (k : R)
    (eqn : ∀i, u i^2=k*a i^2) : polar u a=k*F a := by
  simp [polar, F, eqn]
  ring

/-- With third pivot z the tangent-plane polar determinant is a unit
at every good prime for a center with three unit coordinates. -/
theorem tangent_quad_det {R : Type*} [CommRing R] (x y z : R) :
    (x*z^4+z*x^4)*(y*z^4+z*y^4)-(z*x^2*y^2)^2 =
      x*y*z^5*(x^3+y^3+z^3) := by ring

/-- Taylor's congruence underlying the exact tangent cosets modulo m². -/
theorem tangent_lift_iff (a b : Vec ℤ) {m f : ℤ} (mn : m≠0) (ha : F a=f) :
    m^2∣F (step a b m)-f ↔ m∣3*polar a b := by
  rw [coefficients,ha]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k-3*polar b a-m*F b,?_⟩
    apply mul_left_cancel₀ mn
    linear_combination hk
  · rintro ⟨k,hk⟩
    exact ⟨k+3*polar b a+m*F b,by linear_combination m*hk⟩

/-- A center already solving the target modulo m² suffices. -/
theorem tangent_lift_mod_iff (a b : Vec ℤ) {m n : ℤ} (mn : m≠0)
    (ha : m^2∣F a-n) :
    m^2∣F (step a b m)-n ↔ m∣3*polar a b := by
  have eqn := tangent_lift_iff a b (m:=m) mn rfl
  constructor
  · exact fun hh => eqn.mp (by simpa using dvd_sub hh ha)
  · exact fun hh => by simpa using dvd_add (eqn.mpr hh) ha

/-- For e=3k+r, the aligned tangent generators (p^k,−p^k,0),
(0,p^(k+r),0) give a congruence lattice of the limiting index. -/
theorem sharp_axis (p u v w a : ℤ) (k r : ℕ) :
    p^(3*k+r) ∣ (p^k*u)^3+(-p^k*u+p^(k+r)*v)^3+(a+p^(3*k+r)*w)^3-a^3 := by
  have h : p^(3*k+r)=(p^k)^3*p^r := by rw [←pow_mul,pow_add]; congr 2; omega
  rw [h,pow_add]
  refine ⟨3*u^2*v-3*p^r*u*v^2+(p^r)^2*v^3+
    3*a^2*w+3*a*(p^k)^3*p^r*w^2+((p^k)^3*p^r)^2*w^3,?_⟩
  ring

#print axioms coefficients
#print axioms separate
#print axioms repeated_polar
#print axioms tangent_quad_det
#print axioms tangent_lift_mod_iff
#print axioms sharp_axis
end ThreeCubesResearch.AffineCongruenceLattice
