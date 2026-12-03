import Mathlib

/-! Arithmetic of rational tangent transitions between third coordinates in one cube class. -/

namespace ThreeCubesResearch.RepeatedCoordinateCubeClasses

variable {R : Type*} [CommRing R]

def den (n z : R) : R := 2*z^3-n
def num (n z : R) : R := z*(2*n-z^3)
def mulNum (n z : R) : R := -(n+z^3)

theorem transport_identity (n z : R) :
    n*(den n z)^3-(num n z)^3=(n-z^3)*(mulNum n z)^3 := by
  unfold den num mulNum
  ring

theorem tangent_transfer {K : Type*} [Field K] (n z M A : K)
    (h : n=z^3+M*A^3) (hd : den n z ≠ 0) :
    n=(num n z / den n z)^3+M*(A*(mulNum n z / den n z))^3 := by
  have e := transport_identity n z
  have eq' : n - z^3 = M*A^3 := by rw [h]; ring
  rw [eq'] at e
  field_simp [hd]
  linear_combination e

theorem tangent_divisor_characterization (n z w : R) :
    w*den n z = num n z ↔ (2*z^3-n)*(w+2*z)=3*z^4 := by
  unfold den num
  constructor <;> intro h <;> linear_combination h

theorem tangent_denom_dvd (n z w : ℤ) (e : w*den n z=num n z) :
    den n z ∣ 3*n*z := by
  refine ⟨2*w+z, ?_⟩
  unfold num den at *
  linear_combination -2*e

theorem tangent_size (n z w : ℤ) (hn : n≠0) (hz : z≠0)
    (e : w*den n z = num n z) : z^2 ≤ 2*|n| := by
  have q := tangent_denom_dvd n z w e
  have nz : 3*n*z ≠ 0 := by positivity
  have d : |den n z| ≤ |3*n*z| :=
    Int.le_of_dvd (abs_pos.mpr nz) (by simpa only [abs_dvd_abs] using q)
  have a : 2*|z|^3 ≤ 3*|n| *|z| + |n| := by
    calc
      2*|z|^3 = |den n z + n| := by simp [den, abs_mul]
      _ ≤ |den n z|+|n| := abs_add_le _ _
      _ ≤ 3*|n| *|z|+|n| := by simpa [abs_mul] using add_le_add_right d |n|
  have z1 : 1 ≤ |z| := abs_pos.mpr hz
  have nn : |n| ≤ |n| *|z| := by nlinarith only [mul_nonneg (abs_nonneg n) (sub_nonneg.mpr z1)]
  have h : |z|^2*|z| ≤ (2*|n|)*|z| := by linarith only [a,nn]
  have h' := le_of_mul_le_mul_right h (abs_pos.mpr hz)
  simpa using h'

/-- Signed content is forced once the reduced positive pair has been determined. -/
theorem signed_content_unique (n M x y g h : ℤ) (hn : n ≠ 0)
    (a : n = g^3*(x^3-M*y^3)) (b : n = h^3*(x^3-M*y^3)) : g=h := by
  have d : x^3-M*y^3 ≠ 0 := by rintro e; rw [e,mul_zero] at a; exact hn a
  exact (Odd.pow_injective (by decide : Odd 3)) (mul_right_cancel₀ d (a.symm.trans b))

/-- Away from 2 and the level, a pole on a normalized coordinate stays a pole. -/
theorem pole_reduction {K : Type*} [Field K] (n a b : K) (ha : a ≠ 0)
    (h2 : (2 : K) ≠ 0) (hb : b = 0) :
    a*(2*n*b^3-a^3) ≠ 0 ∧ 2*a^3-n*b^3 ≠ 0 := by
  subst b
  simp [ha,h2]

/-- The exact normalized equation and the second identity controlling the denominator. -/
theorem normalized_equations (n g a b : ℤ) (hg : g ≠ 0)
    (e : g*b*den n (g*a)=num n (g*a)) :
    n*(b+2*a)=g^3*a^3*(2*(b+2*a)-3*a) ∧
    den n (g*a)*(2*(b+2*a)-3*a)=3*n*a := by
  unfold num den at *
  have q : g*(b*(2*(g*a)^3-n)-a*(2*n-(g*a)^3))=0 := by linear_combination e
  have r := (mul_eq_zero.mp q).resolve_left hg
  constructor
  · linear_combination -r
  · linear_combination 2*r

/-- For a primitive direction, the numerator of the direction contributes a full cube
to the level, and the primitive linear denominator divides three times the cubed content. -/
theorem normalized_divisibility (n g a h : ℤ) (cop : IsCoprime a h)
    (e : n*h=g^3*a^3*(2*h-3*a)) : a^3 ∣ n ∧ h ∣ 3*g^3 := by
  constructor
  · exact (cop.pow_left (m:=3)).dvd_of_dvd_mul_right
      ⟨g^3*(2*h-3*a), by linear_combination e⟩
  · exact (cop.symm.pow_right (n:=4)).dvd_of_dvd_mul_right
      ⟨2*g^3*a^3-n, by linear_combination e⟩

theorem normalized_size (n z a h : ℤ) (hh : h≠0) (hn : n≠0)
    (e : n*h=z^3*(2*h-3*a)) : 2*|z|^3 ≤ (3*|a| +1)*|n| := by
  have hj : 2*h-3*a ≠ 0 := by
    rintro q
    rw [q,mul_zero] at e
    exact mul_ne_zero hn hh e
  have one : 1 ≤ |2*h-3*a| := abs_pos.mpr hj
  have direction : 2*|h| ≤ |2*h-3*a| +3*|a| := calc
    2*|h| = |(2*h-3*a)+3*a| := by simp [abs_mul]
    _ ≤ |2*h-3*a| +3*|a| := by simpa [abs_mul] using abs_add_le (2*h-3*a) (3*a)
  have maj : 2*|h| ≤ (3*|a| +1)*|2*h-3*a| := by
    nlinarith only [direction, mul_nonneg (abs_nonneg a) (sub_nonneg.mpr one)]
  have mag := congrArg abs e
  simp only [abs_mul,abs_pow] at mag
  have res : (2*|z|^3)*|2*h-3*a| ≤ ((3*|a| +1)*|n|)*|2*h-3*a| := by
    calc
      (2*|z|^3)*|2*h-3*a| = (2*|h|)*|n| := by linear_combination -2*mag
      _ ≤ ((3*|a| +1)*|n|)*|2*h-3*a| := by
        simpa only [mul_right_comm _ |2*h-3*a| |n|] using mul_le_mul_of_nonneg_right maj (abs_nonneg n)
  exact le_of_mul_le_mul_right res (abs_pos.mpr hj)

theorem two_triples (z : ℤ) :
    z^3+(-1)^3+z^3=2*z^3-1 ∧
    (-z*(3*z^3-1))^3+(3*z^3-1)^3+(3*z^4-2*z)^3=2*z^3-1 := by
  constructor <;> ring

/-- Homogeneous Bézout certificates for nondegeneracy and the height lower bound. -/
theorem bezout_height (n a b : R) :
    let p := a*(2*n*b^3-a^3)
    let q := b*(2*a^3-n*b^3)
    (4*a^2*b*p+(2*a^3-3*n*b^3)*q=3*n^2*b^7) ∧
    ((2*n*b^3-3*a^3)*p+4*n*a*b^2*q=3*a^7) := by
  dsimp
  constructor <;> ring

/-- A signed content times a primitive profile is unique at a nonzero fixed level.
A large-solution theorem for positive profiles therefore forces a small point in a repeated class. -/
theorem repeated_implies_small (n M K a b c d g h : ℤ) (hn : n ≠ 0)
    (first : n=g^3*(a^3-M*b^3)) (second : n=h^3*(c^3-M*d^3)) (diff : g*a≠h*c)
    (unique : K ≤ max (a^3) (M*b^3) → K ≤ max (c^3) (M*d^3) → a=c ∧ b=d) :
    max (a^3) (M*b^3)<K ∨ max (c^3) (M*d^3)<K := by
  by_contra! hi
  obtain ⟨rfl,rfl⟩ := unique hi.1 hi.2
  exact diff (congrArg (·*a) (signed_content_unique n M a b g h hn first second))

def halfSum (t : ℤ) := 6912*t^3+4752*t^2+1089*t+91

theorem halfSum_spec (t : ℤ) :
    5^3+(48*t+11)^3=16*halfSum t ∧ halfSum t % 9 = 1 := by
  constructor
  · unfold halfSum
    ring
  · unfold halfSum
    omega

/-- A half-integral source and an integral endpoint on a hard level for the original surface. -/
theorem mixed_tangent_family (t : ℤ) :
    let b := 48*t+11
    let k := halfSum t
    let L := 2*k-1
    let n := (2*k+1)*L^3
    (5*L)^3+(b*L)^3+(2*L)^3=8*n ∧
    (5*(k+1))^3+(b*(k+1))^3+(-(4*k+1))^3=n ∧
    (-(4*k+1))*den n L=num n L ∧
    (5*L)%2=1 ∧ n%9=3 := by
  dsimp only
  have h := (halfSum_spec t).1
  have hm := (halfSum_spec t).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination (2*halfSum t-1)^3*h
  · linear_combination (halfSum t+1)^3*h
  · unfold den num
    ring
  · omega
  · generalize halfSum t = k at hm ⊢
    have e : k=9*(k/9)+1 := by omega
    rw [e]
    ring_nf
    omega

#print axioms repeated_implies_small
#print axioms halfSum_spec
#print axioms mixed_tangent_family
#print axioms normalized_equations
#print axioms normalized_divisibility
#print axioms normalized_size
#print axioms two_triples
#print axioms bezout_height
#print axioms transport_identity
#print axioms tangent_transfer
#print axioms tangent_divisor_characterization
#print axioms tangent_denom_dvd
#print axioms tangent_size
#print axioms signed_content_unique
#print axioms pole_reduction

end ThreeCubesResearch.RepeatedCoordinateCubeClasses
