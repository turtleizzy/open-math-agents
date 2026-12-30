import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Three collinear points on a diagonal plane, constructed from a single split point. -/

namespace ThreeCubesResearch.ICN.Line

variable {R : Type*} [CommRing R]

def quad (a b : R) := a ^ 2 + a * b + b ^ 2
def diff (a b : R) := (a - b) * (2 * a + b) * (a + 2 * b)
def left (a b c : R) := a ^ 3 - 3 * a ^ 2 * b - 6 * a * b ^ 2 - b ^ 3 + 9 * c ^ 3
def right (a b c : R) := -a ^ 3 - 6 * a ^ 2 * b - 3 * a * b ^ 2 + b ^ 3 + 9 * c ^ 3
def cut (q N c : R) := q ^ 3 - 27 * N * c ^ 3
def coeff (q N c : R) := -27 * (N - c ^ 3) * cut q N c
def third (q N c j : R) := -3 * c * (q * j - 3 * N)
def denom (q h c j : R) := -3 * h * (q * j - 3 * c ^ 3)

theorem pair (a b c : R) :
    left a b c + right a b c = -9 * (a * b * (a + b) - 2 * c ^ 3) ∧
    left a b c - right a b c = diff a b ∧
    diff a b ^ 2 = 4 * quad a b ^ 3 - 27 * (a * b * (a + b)) ^ 2 := by
  unfold left right diff quad
  constructor
  · ring
  constructor <;> ring

theorem plane {a b c N : R} (h : a * b * (a + b) = N + c ^ 3) :
    left a b c ^ 3 + right a b c ^ 3 = coeff (quad a b) N c := by
  have e : N = a * b * (a + b) - c ^ 3 := by linear_combination -h
  rw [e]
  unfold left right coeff cut quad
  ring

theorem discriminant {a b c N : R} (h : a * b * (a + b) = N + c ^ 3) :
    diff a b ^ 2 + 27 * (N - c ^ 3) ^ 2 = 4 * cut (quad a b) N c := by
  rw [(pair a b c).2.2, h]
  unfold cut
  ring

theorem relation (q N c j : R) :
    third q N c j ^ 3 + coeff q N c * j ^ 3 - N * (-3 * (q * j - 3 * c ^ 3)) ^ 3 =
      729 * N * c ^ 3 * (N - c ^ 3) * (j ^ 3 - q * j + N + c ^ 3) := by
  unfold third coeff cut
  ring

theorem roots {a b c N : R} (h : a * b * (a + b) = N + c ^ 3) (j : R) :
    j ^ 3 - quad a b * j + N + c ^ 3 = (j - a) * (j - b) * (j + (a + b)) := by
  unfold quad
  linear_combination -h

theorem triple {a b c n h j : R} (hs : a * b * (a + b) = n * h ^ 3 + c ^ 3)
    (hj : j = a ∨ j = b ∨ j = -(a + b)) :
    (j * left a b c) ^ 3 + (j * right a b c) ^ 3 +
      third (quad a b) (n * h ^ 3) c j ^ 3 = n * denom (quad a b) h c j ^ 3 := by
  have e := relation (quad a b) (n * h ^ 3) c j
  rw [roots hs] at e
  have h0 : (j - a) * (j - b) * (j + (a + b)) = 0 := by
    rcases hj with rfl | rfl | rfl <;> simp
  rw [h0, mul_zero] at e
  rw [mul_pow,mul_pow, ← mul_add, plane hs]
  unfold denom
  linear_combination e

theorem projection (q N c h i j : R) :
    third q N c i * denom q h c j - third q N c j * denom q h c i =
      27 * c * h * q * (N - c ^ 3) * (i - j) := by
  unfold third denom
  ring

theorem common_line (q N c h j : R) :
    c * N * denom q h c j - h * c ^ 3 * third q N c j =
      -3 * c * h * q * (N - c ^ 3) * j := by
  unfold third denom
  ring

#print axioms pair
#print axioms plane
#print axioms discriminant
#print axioms triple
#print axioms projection
#print axioms common_line

end ThreeCubesResearch.ICN.Line
