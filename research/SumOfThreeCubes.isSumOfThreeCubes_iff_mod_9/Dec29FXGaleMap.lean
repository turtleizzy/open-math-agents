import Dec29FXGaleRank
import Mathlib.Tactic.Ring

/-! The reciprocal formula in conic coordinates and the projective inverse. -/

namespace ThreeCubesResearch.FX.Gale
open Matrix Finset

abbrev Six (K : Type*) := Fin 6 → K
abbrev Three (K : Type*) := Fin 3 → K
abbrev Columns (K : Type*) := Matrix (Fin 3) (Fin 6) K

def five {K : Type*} [CommMonoid K] (d : Six K) (i : Fin 6) : K :=
  ∏ j ∈ univ.erase i, d j

theorem five_mul {K : Type*} [CommMonoid K] (d : Six K) (i : Fin 6) :
    five d i * d i = ∏ j, d j :=
  prod_erase_mul _ _ (mem_univ _)

theorem five_scale {K : Type*} [CommSemiring K] (d : Six K) (a : K) :
    five (a • d) = a^5 • five d := by
  funext i
  simp [five, prod_mul_distrib, card_erase_of_mem]

theorem five_twice {K : Type*} [CommSemiring K] [IsDomain K] {d : Six K}
    (h : ∀ i, d i ≠ 0) :
    five (five d) = (∏ j, d j)^4 • d := by
  have ne : (∏ j, d j) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => h i)
  have prod : (∏ j, five d j) = (∏ j, d j)^5 := by
    apply mul_right_cancel₀ ne
    rw [← prod_mul_distrib]
    simp_rw [five_mul]
    rw [prod_const]
    simp only [card_univ, Fintype.card_fin]
    ring
  funext i
  have nz : five d i ≠ 0 := left_ne_zero_of_mul ((five_mul d i).symm ▸ ne)
  apply mul_right_cancel₀ nz
  rw [five_mul, prod, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (d i), five_mul]
  ring

section
variable {K : Type*} [Field K] {d : Six K} {P R : Columns K}

theorem five_rank (hp : P.rank = 3) (hr : R.rank = 3) (hpr : P * Rᵀ = 0)
    (h : ∀ i, d i ≠ 0) :
    (P * diagonal d * Pᵀ).rank = (R * diagonal (five d) * Rᵀ).rank := by
  rw [gale_rank hp hr hpr h]
  let a := ∏ j, d j
  have ne : a ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => h i)
  have sc : diagonal (five d) = a • diagonal (fun i => (d i)⁻¹) := by
    ext i j
    by_cases ij : i=j
    · subst j
      simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ (h i)
      rw [five_mul, mul_assoc, inv_mul_cancel₀ (h i), mul_one]
    · simp [diagonal_apply_ne _ ij]
  rw [sc, Matrix.mul_smul, Matrix.smul_mul]
  exact (rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ne)).symm

theorem projective_outer {x z : Three K} {a : K}
    (hx : x ≠ 0) (ha : a ≠ 0)
    (hz : ∀ i j, z i * z j = a * (x i * x j)) :
    ∃ k : K, k ≠ 0 ∧ z = k • x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have hn : z i ≠ 0 := by
    intro e
    exact (mul_ne_zero ha (mul_ne_zero hi hi)) (by rw [← hz, e, zero_mul])
  refine ⟨a * x i / z i, div_ne_zero (mul_ne_zero ha hi) hn, ?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  exact (eq_div_iff hn).mpr (by rw [mul_comm (z j), hz, mul_assoc])

def expands {A : Type*} [CommSemiring A] (P : Columns A) (x : Three A) (d : Six A) : Prop :=
  ∀ i j, x i * x j = ∑ l, d l * (P i l * P j l)

theorem projective_inverse {x z : Three K} {e f : Six K} {a b : K}
    (hx : x ≠ 0) (hd : ∀ i, d i ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : expands P x d) (hq : expands P z f)
    (hy : e = a • five d) (hz : f = b • five e) :
    ∃ k : K, k ≠ 0 ∧ z = k • x := by
  rw [hy, five_scale, five_twice hd, smul_smul, smul_smul] at hz
  have ne : (∏ j, d j) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hd i)
  apply projective_outer hx (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 5 ha)) (pow_ne_zero 4 ne))
  intro i j
  rw [hp i j, hq i j, hz, mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end

#print axioms five_twice
#print axioms five_rank
#print axioms projective_inverse
end ThreeCubesResearch.FX.Gale
