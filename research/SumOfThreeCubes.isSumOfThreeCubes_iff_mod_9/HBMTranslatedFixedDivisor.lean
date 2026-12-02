import PrimeDenominatorClasses
import Mathlib.Tactic.FinCases

/-! Local fixed divisors in Heath-Brown and Moroz (2004), Lemma 2.4.
The interpolation bound holds for every integral polynomial of total degree at most three. -/
namespace ThreeCubesResearch.HBMTranslatedFixedDivisor
open PrimeDenominatorForms

def cubic (c : Fin 10 → ℤ) (x y : ℤ) : ℤ :=
  c 0*x^3+c 1*x^2*y+c 2*x*y^2+c 3*y^3+c 4*x^2+c 5*x*y+c 6*y^2+c 7*x+c 8*y+c 9

/-- A triangular ten-point grid detects the fixed divisor up to the exact factorial 6. -/
theorem small_grid {k : ℤ} (c : Fin 10 → ℤ)
    (h : ∀ x y : ℕ, x+y≤3 → k∣cubic c x y) (i : Fin 10) : k ∣ 6*c i := by
  obtain ⟨u0,e0⟩ := h 0 0 (by decide)
  obtain ⟨u1,e1⟩ := h 0 1 (by decide)
  obtain ⟨u2,e2⟩ := h 0 2 (by decide)
  obtain ⟨u3,e3⟩ := h 0 3 (by decide)
  obtain ⟨u4,e4⟩ := h 1 0 (by decide)
  obtain ⟨u5,e5⟩ := h 1 1 (by decide)
  obtain ⟨u6,e6⟩ := h 1 2 (by decide)
  obtain ⟨u7,e7⟩ := h 2 0 (by decide)
  obtain ⟨u8,e8⟩ := h 2 1 (by decide)
  obtain ⟨u9,e9⟩ := h 3 0 (by decide)
  unfold cubic at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  fin_cases i
  · change k ∣ 6*c 0
    refine ⟨(-1)*u0 + (3)*u4 + (-3)*u7 + (1)*u9,?_⟩
    linear_combination (-1)*e0 + (3)*e4 + (-3)*e7 + (1)*e9
  · change k ∣ 6*c 1
    refine ⟨(-3)*u0 + (3)*u1 + (6)*u4 + (-6)*u5 + (-3)*u7 + (3)*u8,?_⟩
    linear_combination (-3)*e0 + (3)*e1 + (6)*e4 + (-6)*e5 + (-3)*e7 + (3)*e8
  · change k ∣ 6*c 2
    refine ⟨(-3)*u0 + (6)*u1 + (-3)*u2 + (3)*u4 + (-6)*u5 + (3)*u6,?_⟩
    linear_combination (-3)*e0 + (6)*e1 + (-3)*e2 + (3)*e4 + (-6)*e5 + (3)*e6
  · change k ∣ 6*c 3
    refine ⟨(-1)*u0 + (3)*u1 + (-3)*u2 + (1)*u3,?_⟩
    linear_combination (-1)*e0 + (3)*e1 + (-3)*e2 + (1)*e3
  · change k ∣ 6*c 4
    refine ⟨(6)*u0 + (-15)*u4 + (12)*u7 + (-3)*u9,?_⟩
    linear_combination (6)*e0 + (-15)*e4 + (12)*e7 + (-3)*e9
  · change k ∣ 6*c 5
    refine ⟨(12)*u0 + (-15)*u1 + (3)*u2 + (-15)*u4 + (18)*u5 + (-3)*u6 + (3)*u7 + (-3)*u8,?_⟩
    linear_combination (12)*e0 + (-15)*e1 + (3)*e2 + (-15)*e4 + (18)*e5 + (-3)*e6 + (3)*e7 + (-3)*e8
  · change k ∣ 6*c 6
    refine ⟨(6)*u0 + (-15)*u1 + (12)*u2 + (-3)*u3,?_⟩
    linear_combination (6)*e0 + (-15)*e1 + (12)*e2 + (-3)*e3
  · change k ∣ 6*c 7
    refine ⟨(-11)*u0 + (18)*u4 + (-9)*u7 + (2)*u9,?_⟩
    linear_combination (-11)*e0 + (18)*e4 + (-9)*e7 + (2)*e9
  · change k ∣ 6*c 8
    refine ⟨(-11)*u0 + (18)*u1 + (-9)*u2 + (2)*u3,?_⟩
    linear_combination (-11)*e0 + (18)*e1 + (-9)*e2 + (2)*e3
  · change k ∣ 6*c 9
    refine ⟨(6)*u0,?_⟩
    linear_combination (6)*e0

/-- For primitive coefficients, every common divisor of all the values divides 6. -/
theorem fixed_divides_six {c u : Fin 10 → ℤ} (primitive : ∑ i, u i*c i=1)
    {k : ℤ} (fixed : ∀ x y : ℤ, k∣cubic c x y) : k∣6 := by
  have each (i : Fin 10) : k ∣ 6*c i := small_grid c (fun x y _ => fixed x y) i
  have summed : k ∣ ∑ i, u i*(6*c i) := Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (each i) _)
  have e : (∑ i, u i*(6*c i))=6 := by
    simp_rw [show ∀ i, u i*(6*c i)=6*(u i*c i) by intro i; ring,←Finset.mul_sum,primitive,mul_one]
  rwa [e] at summed

/-- The sharper homogeneous bound in the earlier binary-form theorem. -/
theorem homogeneous_fixed_divides_two {a b c d u v w z k : ℤ}
    (primitive : u*a+v*b+w*c+z*d=1) (fixed : ∀ x y : ℤ, k∣form a b c d x y) : k∣2 := by
  obtain ⟨U,eU⟩ := fixed 1 0
  obtain ⟨V,eV⟩ := fixed 0 1
  obtain ⟨W,eW⟩ := fixed 1 1
  obtain ⟨Z,eZ⟩ := fixed (-1) 1
  simp only [form] at eU eV eW eZ
  refine ⟨2*u*U+v*(W+Z-2*V)+w*(W-Z-2*U)+2*z*V,?_⟩
  linear_combination -2*primitive+(2*u-2*w)*eU+(2*z-2*v)*eV+(v+w)*eW+(v-w)*eZ

/-- Prime divisibility of the scalar translate reduces to the center if the prime divides
the modulus, and to the unrestricted form if it does not. -/
theorem local_fixed_iff {a b c d r s : ℤ} {M p : ℕ} (hp : p.Prime) :
    (∀ x y : ℤ, (p : ℤ)∣form a b c d (r+M*x) (s+M*y)) ↔
    (if p∣M then (p : ℤ)∣form a b c d r s else ∀ x y : ℤ, (p : ℤ)∣form a b c d x y) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases e : p∣M
  · rw [if_pos e]
    constructor
    · intro h
      simpa using h 0 0
    · intro h x y
      have m0 : (M : ZMod p)=0 := (CharP.cast_eq_zero_iff (ZMod p) p M).2 e
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 h
      push_cast [form] at h' ⊢
      simpa [m0] using h'
  · rw [if_neg e]
    constructor
    · intro h x y
      have m0 : (M : ZMod p)≠0 := by simpa [CharP.cast_eq_zero_iff (ZMod p) p] using e
      let lift (b z : ℤ) : ℤ := (((z : ZMod p)-b)/(M : ZMod p)).val
      have lift_correct (b z : ℤ) : ((b+(M:ℤ)*lift b z : ℤ) : ZMod p) = z := by
        simp [lift,m0,mul_comm (M:ZMod p)]
      have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (h (lift r x) (lift s y))
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
      simp only [form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at eq ⊢
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at lift_correct
      simpa only [lift_correct] using eq
    · exact fun h x y => h _ _

#print axioms fixed_divides_six
#print axioms homogeneous_fixed_divides_two
#print axioms local_fixed_iff
end ThreeCubesResearch.HBMTranslatedFixedDivisor
