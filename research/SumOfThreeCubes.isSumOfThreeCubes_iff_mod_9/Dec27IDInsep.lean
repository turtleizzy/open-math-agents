import Mathlib

/-! A characteristic-three obstruction used at the first change of a weighted face.
    The argument permits any fractional linear parameter. -/

namespace ThreeCubesResearch.IDInsep

open Polynomial

local notation "F" => ZMod 3
local notation "R" => Polynomial F
local notation "K" => RatFunc F
local notation "ι" => algebraMap R K

lemma derivCube (P : R) : derivative (P^3) = 0 := by
  rw [derivative_pow, ZMod.natCast_self]
  simp

lemma derivSquare (P : R) : derivative (P^2) = 2*P*derivative P := by
  rw [derivative_pow]
  norm_num [C_ofNat]

lemma cleared {P Q A B M N : R} (hb : B ≠ 0)
    (eq : P^2 * B^3 * N = Q^2 * B^3 * M + Q^2 * A^3 * N) :
    Q^3 * (derivative M * N - M * derivative N) =
      2*P*N^2*(derivative P * Q - P * derivative Q) := by
  have eq' := congrArg (fun T => derivative T) eq
  simp only [derivative_mul, map_add, derivCube, derivSquare] at eq'
  apply mul_left_cancel₀ (pow_ne_zero 3 hb)
  linear_combination (2 * derivative Q * N + Q * derivative N) * eq - Q * N * eq'

lemma degreeGap {P Q N W : R} (hq : Q ≠ 0) (hc : IsCoprime P Q)
    (hw : IsUnit W) (hn : N.natDegree ≤ 1)
    (eq : Q^3 * W = 2*P*N^2*(derivative P*Q - P*derivative Q)) : False := by
  have hp : IsUnit P := by
    apply hc.pow_right (n := 3) |>.isUnit_of_dvd
    apply hw.dvd_mul_right.mp
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hp0 := natDegree_eq_zero_of_isUnit hp
  rw [derivative_of_natDegree_zero hp0, zero_mul, zero_sub] at eq
  have hq0 : Q.natDegree ≠ 0 := by
    intro hz
    rw [derivative_of_natDegree_zero hz, mul_zero, neg_zero, mul_zero] at eq
    exact mul_ne_zero (pow_ne_zero 3 hq) hw.ne_zero eq
  have hdeg := congrArg natDegree eq
  rw [natDegree_mul (pow_ne_zero 3 hq) hw.ne_zero, natDegree_pow,
    natDegree_eq_zero_of_isUnit hw, natDegree_mul (show 2*P*N^2 ≠ 0 by
      intro hh
      exact mul_ne_zero (pow_ne_zero 3 hq) hw.ne_zero (eq.trans (by rw [hh, zero_mul])))
      (show -(P * derivative Q) ≠ 0 by
        intro hh
        exact mul_ne_zero (pow_ne_zero 3 hq) hw.ne_zero (eq.trans (by rw [hh, mul_zero]))),
    natDegree_neg] at hdeg
  have h1 := natDegree_mul_le (p := 2*P) (q := N^2)
  have h2 := natDegree_mul_le (p := (2 : R)) (q := P)
  have h3 := natDegree_mul_le (p := P) (q := derivative Q)
  have h4 := natDegree_derivative_lt hq0
  have h5 : natDegree (2 : R) = 0 := by simp
  rw [natDegree_pow] at h1
  omega

theorem mobius_not_square_cube (D C : K) (M N : R)
    (hn : N ≠ 0) (hn' : N.natDegree ≤ 1)
    (hw : IsUnit (derivative M * N - M * derivative N)) :
    D^2 ≠ ι M / ι N + C^3 := by
  intro e
  have nz : ∀ (P : R), P ≠ 0 → ι P ≠ 0 := by
    intro P hp hz
    exact hp (RatFunc.algebraMap_injective F (hz.trans (map_zero ι).symm))
  have hd := nz D.denom D.denom_ne_zero
  have hc := nz C.denom C.denom_ne_zero
  have hnn := nz N hn
  have eq :
      D.num^2*C.denom^3*N = D.denom^2*C.denom^3*M+D.denom^2*C.num^3*N := by
    apply RatFunc.algebraMap_injective F
    simp only [map_mul, map_add, map_pow]
    rw [← D.num_div_denom, ← C.num_div_denom] at e
    field_simp at e
    linear_combination e
  exact degreeGap D.denom_ne_zero D.isCoprime_num_denom hw hn' (cleared C.denom_ne_zero eq)

theorem not_square_cube (D C : K) : D^2 ≠ RatFunc.X + C^3 := by
  simpa using mobius_not_square_cube D C X 1 one_ne_zero (by simp) (by simp)

theorem not_square_cube_inv (D C : K) : D^2 ≠ (RatFunc.X : K)⁻¹ + C^3 := by
  simpa using mobius_not_square_cube D C 1 X X_ne_zero (by simp) (by simp)

lemma cancel_linear (A B : K) (ha : A ≠ 0) :
    A ≠ RatFunc.X * A^3 + B^3 := by
  intro h
  apply not_square_cube (1/A) (B/A)
  field_simp
  linear_combination h

lemma cancel_inverse (A B : K) (ha : A ≠ 0) :
    A ≠ (RatFunc.X : K)⁻¹ * A^3 + B^3 := by
  intro h
  apply not_square_cube_inv (1/A) (B/A)
  have hx : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
  field_simp at h ⊢
  linear_combination h

lemma cancel_reciprocal (A B : K) (ha : A ≠ 0) :
    A ≠ RatFunc.X * A^3 + (RatFunc.X : K)⁻¹ * B^3 := by
  intro h
  have hx : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
  apply cancel_inverse (RatFunc.X * A) B (mul_ne_zero hx ha)
  field_simp at h ⊢
  linear_combination h

#print axioms cancel_linear
#print axioms cancel_reciprocal
#print axioms mobius_not_square_cube
#print axioms not_square_cube
#print axioms not_square_cube_inv

end ThreeCubesResearch.IDInsep
