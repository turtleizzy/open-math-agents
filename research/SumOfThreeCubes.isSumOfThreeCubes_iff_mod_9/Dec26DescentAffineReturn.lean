import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! Explicit integral returns from a representation with denominator three. -/

namespace ThreeCubesResearch.Dec26DescentAffineReturn

/-- The denominator-free test at the prescribed free coordinate w.
The incoming residual is D. The rational slope is q/r, with r nonzero. -/
theorem return_of_test {D w m l q r v x : ℤ} (hr : r ≠ 0)
    (hd : 4 * D = m ^ 3 - l ^ 3) (hs : r ^ 2 * l = m * q ^ 2)
    (hv : r * v = q * (2 * w - l)) (hx : 2 * x = m + v) :
    w ^ 3 + D = x ^ 3 + (m - x) ^ 3 + (w - l) ^ 3 := by
  have hsq : m * v ^ 2 = l * (2 * w - l) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    linear_combination m * (r * v + q * (2 * w - l)) * hv -
      (2 * w - l) ^ 2 * hs
  have hv' : v = 2 * x - m := by omega
  rw [hv'] at hsq
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination hd - 3 * hsq

/-- The quartic condition for a prescribed, explicitly 3-nonintegral input. -/
def quartic (a b : ℤ) : ℤ := 37 * a ^ 4 + 118 * a ^ 2 * b ^ 2 + 37 * b ^ 4

def residual (a b : ℤ) : ℤ := 128 * (b ^ 6 - a ^ 6)

def freeCoordinate (a b k : ℤ) : ℤ := 4 * a ^ 2 + b * k

theorem old_pair {a b C : ℤ} (h : C ^ 2 = quartic a b) :
    (9 * (b ^ 2 - a ^ 2) + C) ^ 3 + (9 * (b ^ 2 - a ^ 2) - C) ^ 3 =
      27 * residual a b := by
  unfold quartic at h
  unfold residual
  linear_combination 54 * (b ^ 2 - a ^ 2) * h

theorem new_triple (a b k : ℤ) :
    freeCoordinate a b k ^ 3 + residual a b =
      (a * k + 4 * b ^ 2) ^ 3 + (-a * k + 4 * b ^ 2) ^ 3 +
        (freeCoordinate a b k - 8 * a ^ 2) ^ 3 := by
  unfold freeCoordinate residual
  ring

/-- Both the prescribed old representation and its integral replacement. -/
theorem progression_return {a b C : ℤ} (h : C ^ 2 = quartic a b) (k : ℤ) :
    let w := freeCoordinate a b k
    let n := w ^ 3 + residual a b
    (27 * n = (9 * (b ^ 2 - a ^ 2) + C) ^ 3 + (9 * (b ^ 2 - a ^ 2) - C) ^ 3 +
      (3 * w) ^ 3) ∧
    (n = (a * k + 4 * b ^ 2) ^ 3 + (-a * k + 4 * b ^ 2) ^ 3 +
      (w - 8 * a ^ 2) ^ 3) := by
  dsimp only
  exact ⟨by linear_combination -(old_pair h), new_triple a b k⟩

theorem old_pair_primitive {a b C : ℤ} (h : C ^ 2 = quartic a b)
    (ha : (3 : ℤ) ∣ a) (hb : ¬(3 : ℤ) ∣ b) :
    ¬(3 : ℤ) ∣ 9 * (b ^ 2 - a ^ 2) + C ∧
    ¬(3 : ℤ) ∣ 9 * (b ^ 2 - a ^ 2) - C := by
  have ha' := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr ha
  have hb' : (b : ZMod 3) ≠ 0 := fun hh => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hh)
  have hh := congrArg (fun n : ℤ => (n : ZMod 3)) h
  simp only [quartic, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, ha',
    zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
    zero_add] at hh
  have hc : (C : ZMod 3) ≠ 0 := by
    have finite : ∀ u v : ZMod 3, u ≠ 0 → v ^ 2 = 37 * u ^ 4 → v ≠ 0 := by decide
    exact finite _ _ hb' hh
  have nine : (9 : ZMod 3) = 0 := by decide
  constructor <;> intro hdiv
  · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
    push_cast at hz
    rw [nine, zero_mul, zero_add] at hz
    exact hc hz
  · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
    push_cast at hz
    rw [nine, zero_mul, zero_sub, neg_eq_zero] at hz
    exact hc hz

theorem hard_residue {a b w : ℤ} (ha : (3 : ℤ) ∣ a) (hb : ¬(3 : ℤ) ∣ b)
    (hw : w % 3 = 1) : (w ^ 3 + residual a b) % 9 = 3 := by
  let finite : ∀ a b w : ZMod 9,
      3 * a = 0 → 3 * b ≠ 0 → 3 * w = 3 →
      w ^ 3 + 128 * (b ^ 6 - a ^ 6) = 3 := by decide
  have hA : ((3 * a : ℤ) : ZMod 9) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega)
  have hB : ((3 * b : ℤ) : ZMod 9) ≠ 0 := fun h =>
    hb (by have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h; omega)
  have hW : ((3 * w - 3 : ℤ) : ZMod 9) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega)
  push_cast at hA hB hW
  have hf := finite _ _ _ hA hB (sub_eq_zero.mp hW)
  have ht : ((w ^ 3 + residual a b - 3 : ℤ) : ZMod 9) = 0 := by
    unfold residual
    push_cast
    exact sub_eq_zero.mpr hf
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht
  omega

theorem initial_example (w : ℤ) :
    (27 * (w ^ 3 - 182) = (-17 : ℤ) ^ 3 + (-1 : ℤ) ^ 3 + (3 * w) ^ 3) ∧
    (w ^ 3 - 182 = (3 * w - 13) ^ 3 + (14 - 3 * w) ^ 3 + (w - 9) ^ 3) := by
  constructor <;> ring

/-- Homogenizing the explicit example gives a primitive cubic form G. -/
def primeForm (v j : ℤ) : ℤ := 9 * v ^ 3 - 9 * v ^ 2 * j + 3 * v * j ^ 2 - 61 * j ^ 3

theorem prime_form_return (v j : ℤ) :
    let w := 3 * v - j
    let n := 3 * primeForm v j
    n = w ^ 3 - 182 * j ^ 3 ∧
    27 * n = (-17 * j) ^ 3 + (-j) ^ 3 + (3 * w) ^ 3 ∧
    n = (3 * w - 13 * j) ^ 3 + (14 * j - 3 * w) ^ 3 + (w - 9 * j) ^ 3 := by
  dsimp [primeForm]
  exact ⟨by ring, by ring, by ring⟩

theorem seven_filter {D m l s : ℤ} (hd : 4 * D = m ^ 3 - l ^ 3) (hs : m * l = s ^ 2) :
    (D : ZMod 7) = 0 ∨ (D : ZMod 7) = 2 ∨ (D : ZMod 7) = -2 := by
  have finite : ∀ d m l s : ZMod 7, 4 * d = m ^ 3 - l ^ 3 → m * l = s ^ 2 →
      d = 0 ∨ d = 2 ∨ d = -2 := by decide
  have hD := congrArg (fun n : ℤ => (n : ZMod 7)) hd
  have hS := congrArg (fun n : ℤ => (n : ZMod 7)) hs
  push_cast at hD hS
  exact finite _ _ _ _ hD hS

theorem obstructed_residual :
    (1 : ℤ) ^ 3 + (-28 : ℤ) ^ 3 = 27 * (-813) ∧
    ¬(∃ m l s : ℤ, 4 * (-813) = m ^ 3 - l ^ 3 ∧ m * l = s ^ 2) ∧
    ¬(∃ u v : ℤ, (-813 : ℤ) = u ^ 3 + v ^ 3) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rintro ⟨m,l,s,hd,hs⟩
    have hf := seven_filter hd hs
    exact (by decide : ¬(((-813 : ℤ) : ZMod 7) = 0 ∨
      ((-813 : ℤ) : ZMod 7) = 2 ∨ ((-813 : ℤ) : ZMod 7) = -2)) hf
  · rintro ⟨u,v,h⟩
    have hh := congrArg (fun n : ℤ => (n : ZMod 9)) h
    push_cast at hh
    exact (by decide : ∀ x y : ZMod 9, -813 ≠ x ^ 3 + y ^ 3) _ _ hh

theorem example_residual_not_two_cubes : ¬ ∃ x y : ℤ, x ^ 3 + y ^ 3 = 182 := by
  rintro ⟨x,y,h⟩
  set s := x + y with hs
  have hdvd : s ∣ 182 := ⟨x ^ 2 - x * y + y ^ 2, by rw [hs]; linear_combination -h⟩
  have hp : s * (s ^ 2 + 3 * (x - y) ^ 2) = 728 := by rw [hs]; linear_combination 4 * h
  have hspos : 0 < s := by
    by_contra! hh
    have hk := mul_nonpos_of_nonpos_of_nonneg hh
      (show 0 ≤ s ^ 2 + 3 * (x - y) ^ 2 by positivity)
    omega
  have hslt : s < 9 := by
    by_contra! hg
    have hc := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 9) hg 3
    norm_num at hc
    nlinarith [mul_nonneg hspos.le (sq_nonneg (x - y))]
  have hslist : s = 1 ∨ s = 2 ∨ s = 7 := by
    interval_cases s <;> omega
  have hsmod : (s : ZMod 27) = 1 ∨ (s : ZMod 27) = 2 ∨ (s : ZMod 27) = 7 := by
    rcases hslist with h | h | h <;> simp [h]
  have hxy : x ^ 3 + (s - x) ^ 3 = 182 := by simpa [hs] using h
  have hmod := congrArg (fun z : ℤ => (z : ZMod 27)) hxy
  push_cast at hmod
  exact (by decide : ∀ S X : ZMod 27, S = 1 ∨ S = 2 ∨ S = 7 →
    X ^ 3 + (S - X) ^ 3 ≠ 182) _ _ hsmod hmod

theorem elliptic_projection {t Y : ℚ}
    (h : Y ^ 2 = 37 * t ^ 4 + 118 * t ^ 2 + 37) :
    (37 * t * Y) ^ 2 =
      (37 * t ^ 2) ^ 3 + 118 * (37 * t ^ 2) ^ 2 + 1369 * (37 * t ^ 2) := by
  linear_combination 37 ^ 2 * t ^ 2 * h

theorem seed_on_quartic : (64 : ℤ) ^ 2 = quartic 3 1 := by norm_num [quartic]

end ThreeCubesResearch.Dec26DescentAffineReturn

#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.return_of_test
#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.progression_return
#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.old_pair_primitive
#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.hard_residue
#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.initial_example
#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.elliptic_projection

#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.prime_form_return
#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.obstructed_residual
#print axioms ThreeCubesResearch.Dec26DescentAffineReturn.example_residual_not_two_cubes
