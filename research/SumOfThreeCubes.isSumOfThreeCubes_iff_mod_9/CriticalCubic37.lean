module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.CriticalCubic37

open Polynomial
public abbrev F := ZMod 37
@[expose] public noncomputable def base (mono : Bool) : F[X] :=
  if mono then X^3 else X^2 * (X+C 3)
public noncomputable def branch (l : F) (mono : Bool) : F[X] :=
  C 19 * (C (-l) * (base mono)^3 + C 114)

private def hc (mono : Bool) (v h : ℕ) : F :=
  if mono then (if h=3*v then 1 else 0)
  else if 2*v≤h then
    (Nat.fast_choose v (h-2*v) : F) * 3^(v-(h-2*v))
  else 0

private theorem base_coeff (mono : Bool) (v h : ℕ) :
    ((base mono)^v).coeff h = hc mono v h := by
  cases mono
  · simp only [base, hc, Bool.false_eq_true, if_false, mul_pow, ← pow_mul]
    rw [mul_comm, coeff_mul_X_pow']
    split_ifs with w
    · rw [coeff_X_add_C_pow, Nat.choose_eq_fast_choose]
      ring
    · rfl
  · simp [base, hc, ← pow_mul, coeff_X_pow]

private def bc (l : F) (mono : Bool) (m h : ℕ) : F :=
  19^m * ∑ j ∈ Finset.range (m+1), (-l)^j * 114^(m-j) *
    (Nat.fast_choose m j : F) * hc mono (3*j) h

private theorem branch_coeff (l : F) (mono : Bool) (m h : ℕ) :
    ((branch l mono)^m).coeff h = bc l mono m h := by
  unfold branch bc
  rw [mul_pow, ← C_pow, coeff_C_mul, add_pow, ← lcoeff_apply, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [lcoeff_apply, mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul, ← pow_mul]
  rw [base_coeff, Nat.choose_eq_fast_choose]
  ring

@[expose] public def entry (h : ℕ → F) (i j : Fin d) : F :=
  (if i=j then -10 else 0)-h ((i.val+1)*37-1-j.val)

private def i2 : List (List (List F)) := [
  [],
  [[29, 36], [3, 14]],
  [],
  [],
  [],
  [],
  [[23, 22], [29, 16]],
  [],
  [[2, 29], [6, 17]],
  [],
  [[12, 7], [6, 3]],
  [[22, 3], [10, 25]],
  [],
  [],
  [[29, 1], [19, 32]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[0, 18], [12, 4]],
  [],
  [],
  [[27, 29], [8, 35]],
  [[21, 19], [3, 31]],
  [],
  [[11, 4], [4, 8]],
  [],
  [[28, 27], [31, 30]],
  [],
  [],
  [],
  [],
  [[35, 3], [17, 15]],
  [],
  [[34, 0], [0, 33]],
  [],
  [],
  [],
  [],
  [[34, 0], [0, 33]],
  [],
  [[16, 0], [0, 22]],
  [],
  [[3, 0], [0, 25]],
  [[16, 0], [0, 22]],
  [],
  [],
  [[3, 0], [0, 25]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[3, 0], [0, 25]],
  [],
  [],
  [[16, 0], [0, 22]],
  [[3, 0], [0, 25]],
  [],
  [[16, 0], [0, 22]],
  [],
  [[34, 0], [0, 33]],
  [],
  [],
  [],
  [],
  [[34, 0], [0, 33]]]
private def i5 : List (List (List F)) := [
  [],
  [[22, 15, 7, 30, 1], [23, 16, 19, 14, 14], [23, 24, 33, 20, 14], [11, 2, 33, 30, 19], [34, 35, 4, 26, 20]],
  [],
  [],
  [],
  [],
  [[3, 13, 11, 8, 7], [1, 24, 3, 1, 3], [7, 30, 21, 0, 32], [2, 17, 3, 35, 24], [4, 27, 20, 34, 32]],
  [],
  [[7, 30, 14, 11, 30], [14, 16, 19, 1, 26], [26, 6, 32, 32, 10], [15, 18, 1, 1, 8], [35, 30, 14, 15, 25]],
  [],
  [[9, 18, 1, 8, 12], [21, 13, 25, 24, 12], [10, 27, 27, 20, 4], [30, 8, 21, 18, 36], [13, 12, 13, 22, 35]],
  [[28, 5, 27, 16, 32], [2, 27, 34, 20, 8], [5, 29, 23, 1, 28], [22, 13, 11, 11, 26], [15, 34, 6, 30, 29]],
  [],
  [],
  [[25, 24, 26, 0, 3], [25, 20, 11, 34, 19], [35, 24, 33, 20, 20], [12, 5, 27, 15, 22], [33, 36, 2, 21, 8]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[36, 8, 21, 12, 3], [29, 21, 9, 4, 20], [11, 14, 16, 11, 34], [5, 36, 2, 36, 11], [21, 31, 12, 29, 11]],
  [],
  [],
  [[24, 31, 12, 24, 29], [9, 15, 21, 14, 0], [30, 35, 11, 9, 11], [11, 30, 14, 26, 29], [25, 2, 33, 30, 36]],
  [[19, 23, 28, 33, 16], [5, 12, 27, 7, 22], [27, 11, 22, 14, 31], [3, 28, 18, 30, 7], [35, 4, 29, 2, 10]],
  [],
  [[20, 23, 28, 8, 20], [8, 34, 20, 18, 2], [6, 12, 20, 15, 15], [26, 4, 29, 15, 18], [8, 0, 0, 1, 36]],
  [],
  [[20, 10, 17, 36, 22], [8, 26, 36, 8, 35], [6, 36, 9, 35, 33], [18, 3, 31, 32, 0], [30, 34, 6, 25, 28]],
  [],
  [],
  [],
  [],
  [[15, 30, 14, 13, 2], [10, 13, 25, 5, 36], [31, 16, 12, 11, 28], [26, 18, 1, 32, 32], [34, 33, 8, 3, 31]],
  [],
  [[24, 0, 0, 0, 0], [0, 30, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 14, 0], [0, 0, 0, 0, 27]],
  [],
  [],
  [],
  [],
  [[24, 0, 0, 0, 0], [0, 30, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 14, 0], [0, 0, 0, 0, 27]],
  [],
  [[10, 0, 0, 0, 0], [0, 28, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 8, 0], [0, 0, 0, 0, 5]],
  [],
  [[1, 0, 0, 0, 0], [0, 2, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 32, 0], [0, 0, 0, 0, 35]],
  [[10, 0, 0, 0, 0], [0, 28, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 8, 0], [0, 0, 0, 0, 5]],
  [],
  [],
  [[1, 0, 0, 0, 0], [0, 2, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 32, 0], [0, 0, 0, 0, 35]],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [[1, 0, 0, 0, 0], [0, 2, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 32, 0], [0, 0, 0, 0, 35]],
  [],
  [],
  [[10, 0, 0, 0, 0], [0, 28, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 8, 0], [0, 0, 0, 0, 5]],
  [[1, 0, 0, 0, 0], [0, 2, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 32, 0], [0, 0, 0, 0, 35]],
  [],
  [[10, 0, 0, 0, 0], [0, 28, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 8, 0], [0, 0, 0, 0, 5]],
  [],
  [[24, 0, 0, 0, 0], [0, 30, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 14, 0], [0, 0, 0, 0, 27]],
  [],
  [],
  [],
  [],
  [[24, 0, 0, 0, 0], [0, 30, 0, 0, 0], [0, 0, 7, 0, 0], [0, 0, 0, 14, 0], [0, 0, 0, 0, 27]]]

private def inv (tab : List (List (List F))) (l : F) (mono : Bool) (i j : Fin d) : F :=
  ((tab.getD ((if mono then 37 else 0) + l.val) []).getD i.val []).getD j.val 0

private def certificate (l : F) (mono : Bool) :=
  (∀ i j : Fin 2, ∑ k, inv i2 l mono i k * entry (bc l mono 12) k j = if i=j then 1 else 0) ∧
  (∀ i j : Fin 5, ∑ k, inv i5 l mono i k * entry (bc l mono 24) k j = if i=j then 1 else 0)

private instance (l : F) (mono : Bool) : Decidable (certificate l mono) := by
  unfold certificate; infer_instance

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check : ∀ (l : F) (mono : Bool), l^12 = 1 → certificate l mono := by
  decide +kernel

/-- Both shifted Cartier blocks are invertible for every nonzero cubic scaling. -/
public theorem cartier_inverse (a : F) (mono : Bool) (h : a ≠ 0) :
    (∃ B : Matrix (Fin 2) (Fin 2) F,
      B * Matrix.of (entry (((branch (a^3) mono)^12).coeff)) = 1) ∧
    (∃ B : Matrix (Fin 5) (Fin 5) F,
      B * Matrix.of (entry (((branch (a^3) mono)^24).coeff)) = 1) := by
  have pow37 : ∀ z : F, z ≠ 0 → (z^3)^12=1 := by decide +kernel
  have verified := check (a^3) mono (pow37 a h)
  constructor
  · refine ⟨Matrix.of (inv i2 (a^3) mono), ?_⟩
    ext i j
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, entry, branch_coeff] using verified.1 i j
  · refine ⟨Matrix.of (inv i5 (a^3) mono), ?_⟩
    ext i j
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, entry, branch_coeff] using verified.2 i j

#print axioms cartier_inverse

end ThreeCubesResearch.CriticalCubic37
