import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra and degree estimates for rational curves with small pole orbits.
The geometric and valued-field arguments are given in Dec29AGIThreeShell.md. -/
namespace ThreeCubesResearch.AGI.ThreeShell

variable {G : Type*} [AddCommGroup G]

/-- Both conjugate endpoints reduce to the same point, or one reduces to zero. -/
theorem orbit {P Q : G} (h : (3 : ℕ) • (P+Q) = 0)
    (hQ : Q = 0 ∨ Q = P) (h2 : ∀ R : G, (2 : ℕ) • R = 0 → R = 0) :
    (3 : ℕ) • P = 0 := by
  rcases hQ with rfl | rfl
  · simpa using h
  · apply h2
    simpa [two_nsmul,smul_add] using h

/-- A small contact prime to three cannot kill a nonzero 3-torsion point. -/
theorem small_contact {P : G} {d : ℕ} (h : (3 : ℕ) • P = 0)
    (h' : d • P = 0) (hd : ¬3 ∣ d) (hmax : d ≤ 5) : P = 0 := by
  have h2 : (2 : ℕ) • P = 0 → P = 0 := by
    intro h2
    have h3 : (3 : ℕ) • P = (2 : ℕ) • P + P := by rw [show 3 = 2+1 by rfl, add_smul, one_nsmul]
    simpa [h3,h2] using h
  rcases (show d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 by omega) with rfl|rfl|rfl|rfl
  · simpa using h'
  · exact h2 h'
  · rw [show (4:ℕ) = 3+1 by rfl,add_smul,h,zero_add,one_nsmul] at h'
    exact h'
  · rw [show (5:ℕ) = 3+2 by rfl,add_smul,h,zero_add] at h'
    exact h2 h'

variable {K : Type*} [Field K]

theorem polar (x y : K) : x^3 + y^3 = (x+y)*(x^2-x*y+y^2) := by ring

/-- The two off-center pairs of coefficients of the conic reduction
are proportional, with nonzero proportionality factors. -/
theorem same_flex (a b x y z w : K) :
    (a+x*w+b*w^2)^3 + (-a+y*w-b*w^2)^3 + (z*w)^3 =
    3*a^2*(x+y)*w + 3*a*(x^2-y^2)*w^2 +
      (x^3+y^3+z^3+6*a*b*(x+y))*w^3 +
      3*b*(x^2-y^2)*w^4 + 3*b^2*(x+y)*w^5 := by ring

theorem paired_zero {a b x y : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (3*a^2*(x+y) = 0 ↔ 3*b^2*(x+y) = 0) ∧
    (3*a*(x^2-y^2) = 0 ↔ 3*b*(x^2-y^2) = 0) := by
  simp [mul_eq_zero,ha,hb]

theorem width_three {e d : ℕ} (h : e+d=3) (hd : 0 < d) :
    d = 1 ∨ d = 2 ∨ e = 0 := by omega

theorem support {a b c : ℕ} (ha : a ≤ 8) (hb : b ≤ 5)
    (ha3 : 3 ∣ a) (hb3 : 3 ∣ b) (hc : 2*a+b=3*c) (hlt : b < a) :
    c ≤ 5 ∧ ¬3 ∣ c ∧ c < a := by omega

/-- When the reduced product is a cube, its total width is divisible by nine. -/
theorem below {a b c : ℕ} (ha : a ≤ 8) (hb : b ≤ 5)
    (ha3 : 3 ∣ a) (hb3 : 3 ∣ b) (hc3 : 3 ∣ c) (hc : 2*a+b=3*c) :
    a ≤ b := by omega

open Polynomial

theorem derivative_bound {A B Z : K[X]} {k : K} (hk : (3 : K)*k ≠ 0)
    (hz : Z.natDegree ≠ 0) (hcz : (Z.natDegree : K) ≠ 0)
    (heq : A^2 * B + Z^3 = C k) :
    A.natDegree < Z.natDegree := by
  have hd : derivative Z ≠ 0 := by
    have hn : Z ≠ 0 := by rintro rfl; simp at hz
    have hlead : Z.leadingCoeff * (Z.natDegree : K) ≠ 0 :=
      mul_ne_zero (leadingCoeff_ne_zero.mpr hn) hcz
    intro h0
    apply hlead
    have hc := congrArg (fun p : K[X] => p.coeff (Z.natDegree-1)) h0
    rw [show (derivative Z).coeff (Z.natDegree-1) =
        (Z.coeff (Z.natDegree-1+1)) * ((Z.natDegree-1+1:ℕ):K) by
          rw [coeff_derivative]; push_cast; ring] at hc
    simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)] using hc
  have hdif := congrArg (fun p : K[X] => derivative p) heq
  simp [derivative_mul,derivative_pow] at hdif
  rw [map_ofNat,map_ofNat] at hdif
  have dv : A ∣ C ((3:K)*k) * derivative Z := by
    refine ⟨3*A*B*derivative Z - 2*Z*derivative A*B - A*Z*derivative B,?_⟩
    rw [map_mul,map_ofNat]
    linear_combination Z * hdif - 3 * derivative Z * heq
  have hle := natDegree_le_of_dvd dv (mul_ne_zero (C_ne_zero.mpr hk) hd)
  have hu := natDegree_mul_le (p:=C ((3:K)*k)) (q:=derivative Z)
  rw [natDegree_C,zero_add] at hu
  exact lt_of_le_of_lt (hle.trans hu) (natDegree_derivative_lt hz)

/-- The competing valuation has nonzero leading and trailing exponents
in the same congruence class mod three. If the first factor carried
more zeros, the reduced Laurent polynomial would be one-sided. -/
theorem one_sided {a b d : ℕ} {l u : ℤ}
    (ha : a ≤ 6) (hb : b ≤ 5) (ha3 : 3 ∣ a) (hb3 : 3 ∣ b)
    (hc : 2*a+b=3*d) (hlt : b < a)
    (hlu : 3 ∣ u-l) (hdeg : (d:ℤ) = max u 0 - min l 0) :
    0 < l ∨ u < 0 ∨ l=0 ∨ u=0 := by omega

theorem equal {A B Z : K[X]} {k : K} (hk : (3 : K)*k ≠ 0)
    (hz : Z.natDegree ≠ 0) (hcz : (Z.natDegree : K) ≠ 0)
    (heq : A^2 * B + Z^3 = C k) (hw : 2*A.natDegree+B.natDegree=3*Z.natDegree) :
    A.natDegree ≤ B.natDegree := by
  have := derivative_bound hk hz hcz heq
  omega

#print axioms orbit
#print axioms small_contact
#print axioms polar
#print axioms same_flex
#print axioms paired_zero
#print axioms width_three
#print axioms support
#print axioms below
#print axioms derivative_bound
#print axioms one_sided
#print axioms equal
end ThreeCubesResearch.AGI.ThreeShell
