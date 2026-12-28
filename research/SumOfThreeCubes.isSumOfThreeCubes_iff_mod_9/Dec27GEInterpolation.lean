import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small interpolation matrices give an exact way to delete chosen
coefficients while controlling the error on any family of linear tests. -/

noncomputable section
open Finset
namespace ThreeCubesResearch.Dec27GE

variable {M I : Type} [Fintype I]

def mass (c : I → ℝ) := ∑ i, |c i|

def act (K : M → I → ℝ) (c : I → ℝ) (u : M) := ∑ j, K u j * c j

theorem act_bound {K : M → I → ℝ} {t : ℝ} (h : ∀ u j, |K u j| ≤ t)
    (c : I → ℝ) (u : M) : |act K c u| ≤ t * mass c := by
  unfold act mass
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h u j) (abs_nonneg _)

def eraseMap (a : I → M) (K : M → I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun c i := c i - act K c (a i)
  map_add' c d := by
    funext i
    simp only [act, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' s c := by
    funext i
    simp only [act, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

variable {a : I → M} {K : M → I → ℝ} {t : ℝ}

theorem mass_bound (hk : ∀ u j, |K u j| ≤ t)
    (ht : 2 * Fintype.card I * t ≤ 1) (c : I → ℝ) :
    mass c ≤ 2 * mass (eraseMap a K c) := by
  have e : mass c ≤ mass (eraseMap a K c) + (Fintype.card I : ℝ) * (t * mass c) := by
    change (∑ i, |c i|) ≤ (∑ i, |c i - act K c (a i)|) + _
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h := abs_add_le (c i - act K c (a i)) (act K c (a i))
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add le_rfl (act_bound hk c _))
  have h0 : 0 ≤ mass c := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [e, mul_le_mul_of_nonneg_right ht h0]

theorem interpolate (hk : ∀ u j, |K u j| ≤ t)
    (ht : 2 * Fintype.card I * t ≤ 1) (b : I → ℝ) :
    ∃ c : I → ℝ, (∀ i, c i - act K c (a i) = b i) ∧ mass c ≤ 2 * mass b := by
  have inj : Function.Injective (eraseMap a K) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c he
    have h := mass_bound (a:=a) hk ht c
    rw [he] at h
    simp only [mass, Pi.zero_apply, abs_zero, sum_const_zero, mul_zero] at h
    funext i
    apply abs_nonpos_iff.mp
    exact (single_le_sum (f:=fun j => |c j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans h
  obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp inj b
  exact ⟨c, fun i => congrFun hc i, hc ▸ mass_bound (a:=a) hk ht c⟩

#print axioms interpolate
end ThreeCubesResearch.Dec27GE
