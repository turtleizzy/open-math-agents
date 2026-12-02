import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace ThreeCubesResearch.CubicThirdSeven

open Polynomial
abbrev F := ZMod 7

noncomputable def third (a : F) : F[X] := C a * X^3 + (X + C (-114*a))
noncomputable def branch (a : F) : F[X] := C (-1) * (third a)^3 + C 114

private def hc (a : F) (v h : ℕ) : F :=
  ∑ k ∈ Finset.range (v+1), (Nat.fast_choose v k : F)*a^k *
    (if 3*k≤h then (Nat.fast_choose (v-k) (h-3*k) : F)*(-114*a)^(v-k-(h-3*k)) else 0)

private theorem third_coeff (a : F) (v h : ℕ) : ((third a)^v).coeff h=hc a v h := by
  unfold third hc
  rw [add_pow, ←lcoeff_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [lcoeff_apply]
  have rearrange : (C a * X^3)^k * (X+C (-114*a))^(v-k) * (v.choose k : F[X]) =
      C ((v.choose k : F)*a^k) * ((X+C (-114*a))^(v-k) * X^(3*k)) := by
    rw [mul_pow,←pow_mul, ←C_pow, ←C_eq_natCast]
    simp only [map_mul]
    ring
  rw [rearrange, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> (simp only [coeff_X_add_C_pow, Nat.choose_eq_fast_choose, mul_zero] <;> ring)

private def bc (a : F) (m h : ℕ) : F :=
  ∑ j ∈ Finset.range (m+1), ((-1:F)^j*114^(m-j))*
    (Nat.fast_choose m j : F)*hc a (3*j) h

private theorem branch_coeff (a : F) (m h : ℕ) :
    ((branch a)^m).coeff h=bc a m h := by
  unfold branch bc
  rw [add_pow,←lcoeff_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [lcoeff_apply,mul_pow,←C_pow,←C_eq_natCast,coeff_mul_C,coeff_C_mul,←pow_mul]
  rw [third_coeff, Nat.choose_eq_fast_choose]
  ring

private def coeffTwo : List (List F) :=
  [[4, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 5, 5, 2, 0, 0, 1, 1, 2, 3, 3, 6, 3, 3, 1, 2, 6, 0, 1],
   [2, 6, 3, 2, 0, 0, 1, 4, 4, 3, 5, 5, 3, 5, 2, 2, 3, 0, 1],
   [1, 1, 3, 5, 5, 3, 5, 4, 2, 6, 5, 3, 5, 1, 4, 2, 2, 0, 1],
   [2, 3, 6, 2, 0, 0, 1, 2, 1, 3, 6, 3, 3, 6, 4, 2, 5, 0, 1],
   [1, 2, 5, 5, 3, 5, 5, 1, 1, 6, 3, 5, 5, 2, 2, 2, 4, 0, 1],
   [1, 4, 6, 5, 6, 6, 5, 2, 4, 6, 6, 6, 5, 4, 1, 2, 1, 0, 1]]

private def coeffFour : List (List F) :=
  [[2, 0, 0, 3, 0, 0, 3, 0, 0, 6, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 6, 3, 2, 3, 6, 1, 0, 0, 4, 3, 1, 3, 4, 2, 0, 5, 2, 6, 4, 5, 6, 1, 3, 5, 3, 2, 5, 6, 3, 1, 2, 3, 4, 5, 0, 1],
   [4, 3, 6, 2, 5, 5, 1, 0, 0, 4, 5, 2, 3, 2, 4, 0, 6, 4, 6, 2, 3, 6, 4, 6, 5, 5, 4, 5, 3, 6, 1, 1, 6, 4, 6, 0, 1],
   [1, 2, 0, 2, 1, 4, 1, 2, 6, 1, 0, 2, 0, 3, 3, 1, 2, 1, 0, 6, 6, 0, 0, 6, 1, 2, 0, 3, 1, 5, 2, 3, 5, 4, 4, 0, 1],
   [4, 5, 5, 2, 6, 3, 1, 0, 0, 4, 6, 4, 3, 1, 1, 0, 3, 1, 6, 1, 6, 6, 2, 5, 5, 6, 1, 5, 5, 5, 1, 4, 5, 4, 3, 0, 1],
   [1, 4, 0, 2, 2, 2, 1, 4, 3, 1, 0, 1, 0, 6, 5, 1, 4, 4, 0, 5, 3, 0, 0, 3, 1, 4, 0, 3, 2, 6, 2, 6, 6, 4, 1, 0, 1],
   [1, 1, 0, 2, 4, 1, 1, 1, 5, 1, 0, 4, 0, 5, 6, 1, 1, 2, 0, 3, 5, 0, 0, 5, 1, 1, 0, 3, 4, 3, 2, 5, 3, 4, 2, 0, 1]]

private def inverseTwo : List (List (List F)) :=
  [[[0, 0], [0, 0]],
   [[3, 0], [3, 5]],
   [[3, 0], [5, 5]],
   [[3, 2], [3, 3]],
   [[3, 0], [6, 5]],
   [[3, 1], [6, 3]],
   [[3, 4], [5, 3]]]

private def inverseFive : List (List (List F)) :=
  [[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[0, 3, 4, 5, 1], [5, 6, 3, 2, 5], [3, 4, 4, 4, 3], [0, 2, 0, 5, 6], [3, 4, 6, 4, 1]],
   [[0, 6, 2, 5, 2], [6, 6, 6, 1, 5], [6, 2, 4, 1, 5], [0, 4, 0, 5, 5], [5, 4, 5, 2, 1]],
   [[3, 1, 1, 1, 4], [0, 5, 0, 4, 2], [1, 1, 1, 0, 6], [3, 6, 2, 5, 3], [3, 3, 2, 0, 2]],
   [[0, 5, 1, 5, 4], [3, 6, 5, 4, 5], [5, 1, 4, 2, 6], [0, 1, 0, 5, 3], [6, 4, 3, 1, 1]],
   [[3, 4, 2, 1, 2], [0, 5, 0, 1, 2], [4, 2, 1, 0, 5], [3, 3, 4, 5, 5], [6, 3, 1, 0, 2]],
   [[3, 2, 4, 1, 1], [0, 5, 0, 2, 2], [2, 4, 1, 0, 3], [3, 5, 1, 5, 6], [5, 3, 4, 0, 2]]]


private def lookup (t : List (List F)) (a : F) (h : ℕ) : F :=
  ((t.getD a.val []).getD h 0)

private def inverse (t : List (List (List F))) (a : F) (i j : Fin d) : F :=
  (((t.getD a.val []).getD i.val []).getD j.val 0)

private def entry (h : ℕ → F) (i j : Fin d) : F :=
  (if i=j then -1 else 0)-h ((i.val+1)*7-1-j.val)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem coefficients_0 : ∀ i : Fin 35, bc 0 2 i=lookup coeffTwo 0 i ∧ bc 0 4 i=lookup coeffFour 0 i := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem coefficients_1 : ∀ i : Fin 35, bc 1 2 i=lookup coeffTwo 1 i ∧ bc 1 4 i=lookup coeffFour 1 i := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem coefficients_2 : ∀ i : Fin 35, bc 2 2 i=lookup coeffTwo 2 i ∧ bc 2 4 i=lookup coeffFour 2 i := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem coefficients_3 : ∀ i : Fin 35, bc 3 2 i=lookup coeffTwo 3 i ∧ bc 3 4 i=lookup coeffFour 3 i := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem coefficients_4 : ∀ i : Fin 35, bc 4 2 i=lookup coeffTwo 4 i ∧ bc 4 4 i=lookup coeffFour 4 i := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem coefficients_5 : ∀ i : Fin 35, bc 5 2 i=lookup coeffTwo 5 i ∧ bc 5 4 i=lookup coeffFour 5 i := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem coefficients_6 : ∀ i : Fin 35, bc 6 2 i=lookup coeffTwo 6 i ∧ bc 6 4 i=lookup coeffFour 6 i := by decide +kernel

private theorem coefficients (a : F) (i : Fin 35) : bc a 2 i=lookup coeffTwo a i ∧ bc a 4 i=lookup coeffFour a i := by
  fin_cases a
  · exact coefficients_0 i
  · exact coefficients_1 i
  · exact coefficients_2 i
  · exact coefficients_3 i
  · exact coefficients_4 i
  · exact coefficients_5 i
  · exact coefficients_6 i

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private theorem inverse_tables :
    ∀ a : F, a≠0 →
      (∀ i j : Fin 2, ∑ k, inverse inverseTwo a i k*entry (lookup coeffTwo a) k j =
        (if i=j then 1 else 0)) ∧
      (∀ i j : Fin 5, ∑ k, inverse inverseFive a i k*entry (lookup coeffFour a) k j =
        (if i=j then 1 else 0)) := by decide +kernel

theorem cartier_inverse (a : F) (ha : a≠0) :
    (∃ B : Matrix (Fin 2) (Fin 2) F, B * (Matrix.of (entry (((branch a)^2).coeff)) : Matrix (Fin 2) (Fin 2) F)=1) ∧
    (∃ B : Matrix (Fin 5) (Fin 5) F, B * (Matrix.of (entry (((branch a)^4).coeff)) : Matrix (Fin 5) (Fin 5) F)=1) := by
  constructor
  · refine ⟨Matrix.of (inverse inverseTwo a), ?_⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert (inverse_tables a ha).1 i j using 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.of_apply, entry]
    rw [branch_coeff, (coefficients a ⟨(k.val+1)*7-1-j.val,by omega⟩).1]
  · refine ⟨Matrix.of (inverse inverseFive a), ?_⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert (inverse_tables a ha).2 i j using 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.of_apply, entry]
    rw [branch_coeff, (coefficients a ⟨(k.val+1)*7-1-j.val,by omega⟩).2]

end ThreeCubesResearch.CubicThirdSeven
