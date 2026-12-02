module

public import Fixed260Groups
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact rational companions of the fixed integral third coordinate 260. -/

namespace ThreeCubesResearch.Fixed260Avoidance

/-- Rational companions of 260 clear any set of at most 110 primes. -/
public theorem avoid (s : Finset ℕ) (prime : ∀ p ∈ s, Nat.Prime p) (size : s.card < 111) :
    ∃ (x y : ℤ) (d : ℕ), 0 < d ∧ x^3+y^3+(260*d : ℤ)^3 = 114*(d : ℤ)^3 ∧
      ∀ p ∈ s, ¬ p ∣ d := Fixed260Groups.avoid s prime size

private theorem small_divisors : ∀ i : Fin 414, (i.val : ℤ) ∣ 17575886 →
    i.val = 1 ∨ i.val = 2 := by decide +kernel

/-- No rational companion pair in the same fiber has denominator one. -/
public theorem no_integral (x y : ℤ) : x^3+y^3+(260 : ℤ)^3 ≠ 114 := by
  intro h
  let s := -(x+y)
  let v := x-y
  have cube : s*(s^2+3*v^2) = 70303544 := by
    dsimp [s,v]
    linear_combination -4*h
  have sd : s ∣ 17575886 := by
    use x^2-x*y+y^2
    dsimp [s]
    linear_combination h
  have pos : 0 < s := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg (show 0 ≤ s^2+3*v^2 by positivity)
    omega
  have bound : s < 414 := by
    by_contra! large
    have h1 : (414 : ℤ)^3 ≤ s^3 := by gcongr
    nlinarith [mul_nonneg pos.le (sq_nonneg v)]
  let idx : Fin 414 := ⟨s.toNat, by omega⟩
  have back : (idx.val : ℤ) = s := Int.toNat_of_nonneg pos.le
  have ds := small_divisors idx (back ▸ sd)
  rcases ds with one | two
  · have eq : s=1 := by omega
    rw [eq] at cube
    omega
  · have eq : s=2 := by omega
    rw [eq] at cube
    have sq : v^2=11717256 := by nlinarith
    have gap : v ≤ -3424 ∨ (-3423 ≤ v ∧ v ≤ 3423) ∨ 3424 ≤ v := by omega
    rcases gap with le | ⟨le,ge⟩ | ge
    · nlinarith [mul_nonneg (by omega : 0 ≤ -3424-v) (by omega : 0 ≤ -v+3424)]
    · nlinarith [mul_nonneg (by omega : 0 ≤ v+3423) (by omega : 0 ≤ 3423-v)]
    · nlinarith [mul_nonneg (by omega : 0 ≤ v-3424) (by omega : 0 ≤ v+3424)]

#print axioms avoid
#print axioms no_integral

end ThreeCubesResearch.Fixed260Avoidance
