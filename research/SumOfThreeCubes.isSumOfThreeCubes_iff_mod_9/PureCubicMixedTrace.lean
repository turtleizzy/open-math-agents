import FixedPureCubicSections

/-! The norm classification and rational trace from the integral pure-cubic tangent. -/
namespace ThreeCubesResearch.PureCubicMixedTrace

variable {R : Type*} [CommRing R]

def norm (A B C : R) := A^3+2*B^3+4*C^3-6*A*B*C

theorem charpoly (θ A B C : R) (ht : θ^3=2) :
    let b := A+B*θ+C*θ^2
    b^3-3*A*b^2+3*(A^2-2*B*C)*b-norm A B C=0 := by
  dsimp [norm]
  linear_combination (B^3+3*B^2*C*θ+3*B*C^2*θ^2+C^3*(θ^3+2))*ht

theorem odd_factor (d u v : R) :
    let A := d*u*v
    let B := d*u^2
    let C := d*v^2
    4*A^3-4*B^3-C^3= -d^3*(2*u^3-v^3)^2 := by dsimp; ring

theorem even_factors (d u v : R) :
    -2*norm (2*d*u*v) (2*d*u^2) (d*v^2)= -8*d^3*(2*u^3-v^3)^2 ∧
    -2*norm (2*d*u*v) (d*u^2) (2*d*v^2)= -4*d^3*(u^3-4*v^3)^2 := by
  constructor <;> unfold norm <;> ring

theorem mixed_point {θ : R} (ht : θ^3=2) (u v : R) :
    let m := 3*u*v
    let y := u*v-2*u^2*θ-v^2*θ^2
    let z := (v-u*θ)^2
    m^3+y^3+z^3= -3*(2*u^3-v^3)^2 ∧
       θ*(m+y)+2*z=0 := by
  dsimp
  have h4 : θ^4=2*θ := by linear_combination θ*ht
  have h5 : θ^5=2*θ^2 := by linear_combination θ^2*ht
  have h6 : θ^6=4 := by linear_combination (θ^3+2)*ht
  constructor <;> ring_nf <;> simp only [ht,h4,h5,h6] <;> ring

def Q (a b : R) := 13*a^2+5*a*b+b^2
def first (a b : R) := 89*a^3+69*a^2*b+6*a*b^2-b^3
def second (a b : R) := 19*a^3+66*a^2*b+21*a*b^2+b^3

theorem rational_trace_pair (u v : R) :
    let D := 3*u*Q (u^3) (v^3)
    (3*u*v*D)^3+(-first (u^3) (v^3))^3+(-second (u^3) (v^3))^3 =
      -3*(2*u^3-v^3)^2*D^3 := by dsimp [Q,first,second]; ring

theorem quadratic_norm (a b : R) : 4*Q a b=(2*b+5*a)^2+27*a^2 := by unfold Q; ring

theorem trace_remainders (a b : R) :
    first a b-(-b+11*a)*Q a b=27*a^2*(b-2*a) ∧
    second a b-(b+16*a)*Q a b= -27*a^2*(b+7*a) := by
  constructor <;> simp only [first,second,Q] <;> ring

theorem three_primitivity : ∀ u v : ZMod 3, v^3-2*u^3≠0 →
    Q (u^3) (v^3)≠0 ∧ first (u^3) (v^3)≠0 ∧ second (u^3) (v^3)≠0 := by decide +kernel

theorem no_other_cancellation {K : Type*} [Field K] {a b : K}
    (ok : (27:K)≠0) (prim : a≠0 ∨ b≠0) (q : Q a b=0) :
    first a b≠0 ∧ second a b≠0 := by
  have ha : a≠0 := by intro h; simp_all [Q]
  obtain ⟨h₁,h₂⟩ := trace_remainders a b
  rw [q,mul_zero,sub_zero] at h₁ h₂
  have unit := mul_ne_zero ok (pow_ne_zero 2 ha)
  constructor
  · intro hz
    have h := (mul_eq_zero.mp (h₁.symm.trans hz)).resolve_left unit
    have eq := sub_eq_zero.mp h
    have hq : (27:K)*a^2=0 := by unfold Q at q; rw [eq] at q; linear_combination q
    exact unit hq
  · intro hz
    have h := (mul_eq_zero.mp (h₂.symm.trans hz)).resolve_left (mul_ne_zero (neg_ne_zero.mpr ok) (pow_ne_zero 2 ha))
    have eq : b= -7*a := by linear_combination h
    have hq : (27:K)*a^2=0 := by unfold Q at q; rw [eq] at q; linear_combination q
    exact unit hq

end ThreeCubesResearch.PureCubicMixedTrace
