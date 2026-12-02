import RamifiedSinglePrimeDirection
import Mathlib.NumberTheory.FLT.Three

/-! Explicit tangent choices at all primes away from six; the prime-producing
binary forms at the two possible content factors; and the parity obstruction. -/
namespace ThreeCubesResearch.RamifiedPrimeLocalCharts

theorem tangent_unit {K : Type*} [Field K] (x y z : K) (six : (6:K) ≠ 0)
    (primitive : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ u v w : K, x^2*u+y^2*v+z^2*w=0 ∧ u^3+v^3+w^3 ≠ 0 := by
  by_cases xy : x^6=y^6
  · by_cases xz : x^6=z^6
    · have hx : x ≠ 0 := by
        rintro rfl
        have hy : y=0 := (pow_eq_zero_iff (by decide : 6≠0)).mp (by simpa using xy.symm)
        have hz : z=0 := (pow_eq_zero_iff (by decide : 6≠0)).mp (by simpa using xz.symm)
        simp [hy,hz] at primitive
      refine ⟨y^2*z^2,x^2*z^2,-2*x^2*y^2,by ring,?_⟩
      have h : (y^2*z^2)^3+(x^2*z^2)^3+(-2*x^2*y^2)^3 = -(6:K)*x^6*x^6 := by
        calc
          _ = y^6*z^6+x^6*z^6-8*x^6*y^6 := by ring
          _ = _ := by rw [←xy,←xz]; ring
      rw [h]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr six) (pow_ne_zero _ hx)) (pow_ne_zero _ hx)
    · exact ⟨z^2,0,-x^2,by ring,fun h => xz (by linear_combination -h)⟩
  · exact ⟨y^2,-x^2,0,by ring,fun h => xy (by linear_combination -h)⟩

theorem parity_obstruction (u v w r s : ZMod 2) (oddF : u^3+v^3+w^3≠0)
    (primitive : r≠0 ∨ s≠0) :
    (u^3+v^3+w^3)*r^2+3*(u^2+v^2+w^2)*r*s+3*(u+v+w)*s^2≠0 := by
  revert u v w r s
  decide +kernel

def bin {R : Type*} [CommRing R] (e g b u l : R) :=
  g*u^3+b^2*u^2*l+3*e*b*u*l^2+3*e^2*l^3

theorem chart {R : Type*} [CommRing R] (e g a b c u l : R)
    (base : a^3+b^3+(3*c)^3=9*e*g) :
    (a*u)^3+(b*u+3*e*l)^3+(3*c*u)^3=9*e*bin e g b u l := by
  dsimp [bin]
  linear_combination u^3*base

theorem endpoints {R : Type*} [CommRing R] (e g b : R) :
    bin e g b 1 0=g ∧ bin e g b 0 1=3*e^2 := by simp [bin]

theorem no_root (e g a b c u l : ℚ) (he : e≠0) (ha : a≠0) (hc : c≠0)
    (opp : a+3*c≠0) (base : a^3+b^3+(3*c)^3=9*e*g) (uv : u≠0 ∨ l≠0) :
    bin e g b u l≠0 := by
  intro zero
  have f := chart e g a b c u l base
  rw [zero,mul_zero] at f
  by_cases hu : u=0
  · subst u
    have hl : l≠0 := by simpa using uv
    simp [bin,he,hl] at zero
  · have hu' := mul_ne_zero ha hu
    have hw : 3*c*u≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) hu
    by_cases hv : b*u+3*e*l=0
    · rw [hv] at f
      have h : a*u= -(3*c*u) := (show Odd 3 by decide).pow_injective (by linear_combination f)
      apply opp
      exact (mul_eq_zero.mp (show (a+3*c)*u=0 by linear_combination h)).resolve_right hu
    · exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree (a*u) (3*c*u)
        (-(b*u+3*e*l)) hu' hw (neg_ne_zero.mpr hv) (by linear_combination f)

/-- When the cubic and middle polar have a common root at the moving prime,
this specific integer must vanish there. -/
theorem moving_prime {K : Type*} [Field K] (D H j u t : K) (unit : u≠0)
    (cubic : D*u^3+t^3=0) (polar : H*u^2+j*t^2=0) : H^3+j^3*D^2=0 := by
  have m : (H^3+j^3*D^2)*u^6 = 0 := by
    calc
      _ = (H*u^2)^3+j^3*(D*u^3)^2 := by ring
      _ = (-(j*t^2))^3+j^3*(-t^3)^2 := by rw [eq_neg_of_add_eq_zero_left polar,
          eq_neg_of_add_eq_zero_left cubic]
      _ = 0 := by ring
  exact (mul_eq_zero.mp m).resolve_right (pow_ne_zero _ unit)

theorem support_nonzero (a c j H : ℚ) (ha : a≠0) (hc : c≠0) (opp : a+c≠0) (hj : j≠0) :
    H^3+j^3*(a^3+c^3)^2≠0 := by
  intro zero
  let D := a^3+c^3
  have Dn : D≠0 := by
    intro h
    have h' : a = -c := (show Odd 3 by decide).pow_injective (by dsimp [D] at h; linear_combination h)
    exact opp (by rw [h']; ring)
  have eq : H^3+j^3*D^2=0 := zero
  have Hn : H≠0 := by
    rintro rfl
    simp [hj,Dn] at eq
  have cube : a^3+c^3=(-j*D/H)^3 := by
    change D=_
    field_simp
    linear_combination eq
  exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree a c (-j*D/H) ha hc
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hj) Dn) Hn) cube

theorem obstruction_examples : (17:ℤ)^3+10^3+(-18)^3=27*3 ∧
    (1:ℤ)^3+17^3+3^3=27*183 := by norm_num

#print axioms tangent_unit
#print axioms parity_obstruction
#print axioms chart
#print axioms endpoints
#print axioms no_root
#print axioms moving_prime
#print axioms support_nonzero
#print axioms obstruction_examples
end ThreeCubesResearch.RamifiedPrimeLocalCharts
