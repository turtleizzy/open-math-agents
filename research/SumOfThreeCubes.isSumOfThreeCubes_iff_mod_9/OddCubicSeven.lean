module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace ThreeCubesResearch.OddCubicSeven

open Polynomial
public abbrev F := ZMod 7

@[expose] public def b (t : Bool) : F := if t then 1 else 0
@[expose] public def scale (t : Bool) : F := if t then 4 else 1
@[expose] public def trace (t : Bool) : F := if t then -4 else -1

public noncomputable def branch (a : F) (t : Bool) : F[X] :=
  C (scale t) * (C (-1) * (C a * X^3 + C (b t) * X)^3 + C 114)

private def hc (a v₀ : F) (v h : ℕ) : F :=
  ∑ k ∈ Finset.range (v+1),
    if v+2*k=h then (v.choose k : F)*a^k*v₀^(v-k) else 0

private theorem third_coeff (a v₀ : F) (v h : ℕ) :
    ((C a * X^3 + C v₀ * X)^v).coeff h = hc a v₀ v h := by
  unfold hc
  rw [add_pow, ← lcoeff_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have eq : 3*k+(v-k)=v+2*k := by have := Finset.mem_range.mp hk; omega
  have mov : (C a * X^3)^k * (C v₀ * X)^(v-k) * (v.choose k : F[X]) =
      C ((v.choose k : F)*a^k*v₀^(v-k)) * X^(v+2*k) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← eq, pow_add, ← C_pow, ← C_pow, ← C_eq_natCast]
    simp only [map_mul]
    ring
  rw [lcoeff_apply, mov, coeff_C_mul, coeff_X_pow]
  by_cases w : v+2*k=h
  · simp [w]
  · simp [w, Ne.symm w]

private def bc (a : F) (t : Bool) (m h : ℕ) : F :=
  scale t ^ m * ∑ j ∈ Finset.range (m+1), ((-1:F)^j*114^(m-j))*
    (m.choose j : F)*hc a (b t) (3*j) h

private theorem branch_coeff (a : F) (t : Bool) (m h : ℕ) :
    ((branch a t)^m).coeff h=bc a t m h := by
  unfold branch bc
  rw [mul_pow, ← C_pow, coeff_C_mul, add_pow, ← lcoeff_apply, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [lcoeff_apply,mul_pow,←C_pow,←C_eq_natCast,coeff_mul_C,coeff_C_mul,←pow_mul]
  rw [third_coeff]
  ring

@[expose] public def entry (t : Bool) (h : ℕ → F) (i j : Fin d) : F :=
  (if i=j then trace t else 0)-h ((i.val+1)*7-1-j.val)

private def i2 : List (List (List F)) := [
  [[0, 0], [0, 0]],
  [[6, 0], [0, 6]],
  [[6, 0], [0, 6]],
  [[6, 0], [0, 6]],
  [[6, 0], [0, 6]],
  [[6, 0], [0, 6]],
  [[6, 0], [0, 6]],
  [[0, 0], [0, 0]],
  [[1, 5], [0, 3]],
  [[1, 3], [0, 3]],
  [[1, 5], [0, 1]],
  [[1, 6], [0, 3]],
  [[1, 6], [0, 1]],
  [[1, 3], [0, 1]]]
private def i5 : List (List (List F)) := [
  [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
  [[6, 0, 0, 0, 0], [0, 6, 0, 0, 3], [0, 0, 5, 0, 0], [6, 0, 0, 6, 0], [0, 0, 0, 0, 6]],
  [[6, 0, 0, 0, 0], [0, 6, 0, 0, 3], [0, 0, 5, 0, 0], [6, 0, 0, 6, 0], [0, 0, 0, 0, 6]],
  [[6, 0, 0, 0, 0], [0, 6, 0, 0, 4], [0, 0, 5, 0, 0], [1, 0, 0, 6, 0], [0, 0, 0, 0, 6]],
  [[6, 0, 0, 0, 0], [0, 6, 0, 0, 3], [0, 0, 5, 0, 0], [6, 0, 0, 6, 0], [0, 0, 0, 0, 6]],
  [[6, 0, 0, 0, 0], [0, 6, 0, 0, 4], [0, 0, 5, 0, 0], [1, 0, 0, 6, 0], [0, 0, 0, 0, 6]],
  [[6, 0, 0, 0, 0], [0, 6, 0, 0, 4], [0, 0, 5, 0, 0], [1, 0, 0, 6, 0], [0, 0, 0, 0, 6]],
  [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
  [[0, 0, 1, 0, 0], [4, 3, 1, 0, 2], [1, 5, 5, 3, 0], [6, 5, 5, 0, 1], [1, 5, 2, 3, 3]],
  [[0, 0, 4, 0, 0], [2, 3, 2, 0, 2], [2, 6, 5, 6, 0], [6, 3, 6, 0, 2], [4, 5, 4, 5, 3]],
  [[2, 6, 4, 0, 5], [5, 6, 1, 5, 4], [1, 3, 6, 0, 2], [3, 1, 2, 4, 4], [3, 2, 2, 0, 2]],
  [[0, 0, 2, 0, 0], [1, 3, 4, 0, 2], [4, 3, 5, 5, 0], [6, 6, 3, 0, 4], [2, 5, 1, 6, 3]],
  [[2, 3, 1, 0, 6], [3, 6, 4, 3, 4], [4, 6, 6, 0, 4], [3, 4, 4, 4, 2], [6, 2, 1, 0, 2]],
  [[2, 5, 2, 0, 3], [6, 6, 2, 6, 4], [2, 5, 6, 0, 1], [3, 2, 1, 4, 1], [5, 2, 4, 0, 2]]]

private def inv (tab : List (List (List F))) (a : F) (t : Bool) (i j : Fin d) : F :=
  ((tab.getD ((if t then 7 else 0) + a.val) []).getD i.val []).getD j.val 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check : ∀ (a : F) (t : Bool), a ≠ 0 →
    (∀ i j : Fin 2, ∑ k, inv i2 a t i k * entry t (bc a t 2) k j = if i=j then 1 else 0) ∧
    (∀ i j : Fin 5, ∑ k, inv i5 a t i k * entry t (bc a t 4) k j = if i=j then 1 else 0) := by
  decide +kernel

/-- Both shifted Cartier blocks over F7 are invertible for every nonzero leading coefficient. -/
public theorem cartier_inverse (a : F) (t : Bool) (h : a ≠ 0) :
    (∃ B : Matrix (Fin 2) (Fin 2) F,
      B * Matrix.of (entry t (((branch a t)^2).coeff)) = 1) ∧
    (∃ B : Matrix (Fin 5) (Fin 5) F,
      B * Matrix.of (entry t (((branch a t)^4).coeff)) = 1) := by
  constructor
  · refine ⟨Matrix.of (inv i2 a t), ?_⟩
    ext i j
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, entry, branch_coeff] using
      (check a t h).1 i j
  · refine ⟨Matrix.of (inv i5 a t), ?_⟩
    ext i j
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, entry, branch_coeff] using
      (check a t h).2 i j

/-- Six affine points at target 1 and nine at target 2, with three additional boundary flexes. -/
public theorem affine_counts :
    (Finset.univ.filter (fun p : F × F => p.1^3+p.2^3=1)).card = 6 ∧
    (Finset.univ.filter (fun p : F × F => p.1^3+p.2^3=2)).card = 9 ∧
    (Finset.univ.filter (fun x : F => x^3+1=0)).card = 3 := by decide +kernel

#print axioms affine_counts
#print axioms cartier_inverse

end ThreeCubesResearch.OddCubicSeven
