import Dec27GEInterpolation

/-! Erasing selected levels in a nonnegative model of linear statistics. -/

noncomputable section
open Finset
namespace ThreeCubesResearch.Dec27GE

variable {M I : Type} [Fintype M] [DecidableEq M] [Fintype I]

def correction (a : I → M) (K : M → I → ℝ) (u : M) (i : I) : ℝ :=
  K u i - if a i = u then 1 else 0

def amend (b : M → ℝ) (a : I → M) (K : M → I → ℝ) (c : I → ℝ) (u : M) : ℝ :=
  b u + act (correction a K) c u

def stat (b : M → ℝ) (φ : M → ℂ) : ℂ := ∑ u, (b u : ℂ) * φ u

variable {a : I → M} {K : M → I → ℝ} {t ε : ℝ} {φ : M → ℂ} {b : M → ℝ}

theorem stat_changed (c : I → ℝ) :
    stat (amend b a K c) φ - stat b φ =
      ∑ i, (c i : ℂ) * (stat (fun u => K u i) φ - φ (a i)) := by
  unfold stat amend act correction
  simp only [← sum_sub_distrib, Complex.ofReal_add, add_mul, add_sub_cancel_left,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, sub_mul,
    sum_sub_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, if_true, mul_sub, mul_sum]
  congr 1
  exact sum_congr rfl fun u _ => by ring

theorem stat_error (c : I → ℝ)
    (hφ : ∀ i, ‖stat (fun u => K u i) φ - φ (a i)‖ ≤ ε) :
    ‖stat (amend b a K c) φ - stat b φ‖ ≤ ε * mass c := by
  rw [stat_changed, mass, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hφ i) (abs_nonneg _)

theorem erase_levels (ha : Function.Injective a) (hk : ∀ u j, |K u j| ≤ t)
    (t0 : 0 ≤ t) (ht : 2 * Fintype.card I * t ≤ 1)
    (hb : ∀ u, u ∉ Set.range a → t * (2 * mass (b ∘ a)) ≤ b u) :
    ∃ B : M → ℝ, (∀ i, B (a i) = 0) ∧ (∀ u, 0 ≤ B u) ∧
      ∀ (φ : M → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ i, ‖stat (fun u => K u i) φ - φ (a i)‖ ≤ ε) →
      ‖stat B φ - stat b φ‖ ≤ ε * (2 * mass (b ∘ a)) := by
  classical
  obtain ⟨c,hc,mc⟩ := interpolate (a:=a) hk ht (b ∘ a)
  have hz : ∀ i, amend b a K c (a i) = 0 := by
    intro i
    have e := hc i
    simp only [Function.comp_apply] at e
    unfold amend act correction
    simp only [ha.eq_iff, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true]
    unfold act at e
    linarith
  refine ⟨amend b a K c,hz,?_,?_⟩
  · intro u
    by_cases h : u ∈ Set.range a
    · obtain ⟨i,rfl⟩ := h
      exact (hz i).symm.le
    have hu : ∀ i, a i ≠ u := fun i hi => h ⟨i,hi⟩
    have lb := ((act_bound hk c u).trans
      (mul_le_mul_of_nonneg_left mc t0)).trans (hb u h)
    have hn := (neg_le_abs (act K c u)).trans lb
    unfold amend
    simp only [act, correction, hu, if_false, sub_zero] at hn ⊢
    linarith
  intro φ ε he hφ
  exact (stat_error c hφ).trans (mul_le_mul_of_nonneg_left mc he)

#print axioms erase_levels
end ThreeCubesResearch.Dec27GE
