import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

/-! An explicit two-cube identity over ℚ(t) with a scalar tenth-power third coordinate. -/
namespace ThreeCubesResearch.MonomialHundredSection

section Polynomials
variable {R : Type*} [CommRing R]

def cyclo (s : R) := s^4 + s^3 + s^2 + s + 1

def quartic (s : R) := s^4 + 13*s^3 - 3*s^2 + 13*s + 1

def twelfth (s : R) :=
  s^12 + 1 - 422*(s^11+s) + 3781*(s^10+s^2) - 6440*(s^9+s^3) +
    18840*(s^8+s^4) - 11382*(s^7+s^5) + 23244*s^6

def twentieth (s : R) :=
  s^20 + 1 + 930*(s^19+s) - 41535*(s^18+s^2) + 208835*(s^17+s^3) -
    772230*(s^16+s^4) + 1033996*(s^15+s^5) - 2912090*(s^14+s^6) +
    2215905*(s^13+s^7) - 5223205*(s^12+s^8) + 1843390*(s^11+s^9) - 5507994*s^10

set_option maxHeartbeats 1200000 in
theorem coefficient_identity (s : R) :
    twentieth s ^ 2 = cyclo s * twelfth s ^ 3 +
      3125*s*(s-1)^2*(s^2-1)^6 * quartic s ^ 6 := by
  unfold twentieth cyclo twelfth quartic
  ring

def a (s : R) := 4 * cyclo s * twelfth s
def b (s : R) := -8 * cyclo s * twentieth s
def h (s : R) := 5*(s^2-1) * quartic s
def twist (v : R) := 2*v*(1-5*v^2) * cyclo (5*v^2)

theorem twist_value (v : R) : twist v = 2*v*(1-(5*v^2)^5) := by
  unfold twist cyclo
  ring

theorem short_model (v : R) :
    let s := 5*v^2
    b s ^ 2 = a s ^ 3 + 16 * twist v ^ 2 * h s ^ 6 := by
  dsimp only
  unfold a b h twist
  linear_combination (64 * cyclo (5*v^2)^2) * coefficient_identity (5*v^2)

def denominator (v : R) :=
  let s := 5*v^2
  6 * a s * h s * (a s ^ 3 + 64 * twist v ^ 2 * h s ^ 6)

theorem homogeneous_section (A B H d : R) (hm : B^2 = A^3+16*d^2*H^6) :
    let P := 36*d*A^3*H^3
    let Q := B*(A^3-128*d^2*H^6)
    (P+Q)^3+(P-Q)^3 = d*(6*A*H*(A^3+64*d^2*H^6))^3 := by
  dsimp only
  linear_combination 6*(36*d*A^3*H^3)*(A^3-128*d^2*H^6)^2 * hm

theorem map_denominator {S : Type*} [CommRing S] (f : R →+* S) (v : R) :
    f (denominator v) = denominator (f v) := by
  simp [denominator, a, h, twist, cyclo, twelfth, quartic, map_ofNat]

end Polynomials

theorem two_cubes {K : Type*} [Field K] (v : K) (hd : denominator v ≠ 0) :
    ∃ x y : K, x^3+y^3 = twist v := by
  let s := 5*v^2
  let P := 36 * twist v * a s ^ 3 * h s ^ 3
  let Q := b s * (a s ^ 3 - 128 * twist v ^ 2 * h s ^ 6)
  refine ⟨(P+Q)/denominator v, (P-Q)/denominator v, ?_⟩
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ hd)]
  exact homogeneous_section (a s) (b s) (h s) (twist v) (short_model v)

theorem scaled_section {K : Type*} [Field K] [CharZero K] (t : K) (ht : t ≠ 0)
    (hd : denominator (50*t^3) ≠ 0) :
    ∃ x y : K, x^3+y^3+(31250000*t^10)^3=100 := by
  obtain ⟨x, y, he⟩ := two_cubes (50*t^3) hd
  refine ⟨x/t, y/t, ?_⟩
  rw [div_pow, div_pow, ← add_div, he, twist_value]
  field_simp [ht]
  ring

/-- An identity in the rational-function field itself. -/
theorem rational_section :
    ∃ x y : RatFunc ℚ, x^3+y^3+(31250000*RatFunc.X^10)^3=100 := by
  apply scaled_section _ RatFunc.X_ne_zero
  let p : Polynomial ℚ := 50 * Polynomial.X ^ 3
  have h0 : denominator p ≠ 0 := by
    intro he
    have hv := congrArg (Polynomial.evalRingHom (0 : ℚ)) he
    rw [map_denominator] at hv
    norm_num [p, denominator, a, h, twist, cyclo, twelfth, quartic] at hv
  have hm := RatFunc.algebraMap_ne_zero h0
  rw [map_denominator] at hm
  simpa [p, RatFunc.algebraMap_X, map_ofNat] using hm

#print axioms rational_section

end ThreeCubesResearch.MonomialHundredSection
