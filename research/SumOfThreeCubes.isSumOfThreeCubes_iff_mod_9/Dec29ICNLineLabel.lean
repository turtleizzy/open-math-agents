import Dec29ICNLine
import Mathlib.Algebra.Field.Basic

/-! Distinct component labels and their product under a chord. -/

namespace ThreeCubesResearch.ICN.Line

variable {K : Type*} [Field K]

theorem label_product {n a b c d e f : K}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (ha : a ^ 3 = n * d ^ 3)
    (h : (a / d = b / e ∧ a / d = c / f) ∨
         ∃ k : K, ∀ x y : K,
           x ^ 3 - n * y ^ 3 = k * (d*x - a*y) * (e*x - b*y) * (f*x - c*y)) :
    (a / d) * (b / e) * (c / f) = n := by
  rcases h with ⟨h₁,h₂⟩ | ⟨k,h⟩
  · rw [← h₁, ← h₂, ← pow_two, ← pow_succ, div_pow, ha]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 3 hd)
  · rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero hd he) hf)]
    have h₁ := h 1 0
    have h₂ := h 0 1
    linear_combination (a*b*c)*h₁ + (d*e*f)*h₂

theorem distinct_roots {a b c n h : K} (h3 : (3 : K) ≠ 0)
    (hs : a * b * (a + b) = n * h ^ 3 + c ^ 3)
    (hcut : cut (quad a b) (n * h ^ 3) c = 0) (hw : n * h ^ 3 ≠ c ^ 3) :
    a ≠ b ∧ a ≠ -(a + b) ∧ b ≠ -(a + b) := by
  have h27 : (27 : K) ≠ 0 := by
    intro he
    apply pow_ne_zero 3 h3
    linear_combination he
  have hd : diff a b ≠ 0 := by
    intro he
    apply mul_ne_zero h27 (pow_ne_zero 2 (sub_ne_zero.mpr hw))
    have hd := discriminant hs
    rw [hcut,he] at hd
    linear_combination hd
  refine ⟨?_,?_,?_⟩
  · intro e
    exact hd (by simp [diff,e])
  · intro e
    have en : 2*a + b = 0 := by linear_combination e
    exact hd (by simp [diff,en])
  · intro e
    have en : a + 2*b = 0 := by linear_combination e
    exact hd (by simp [diff,en])

private theorem label_aux {a b c n h j : K}
    (h3 : (3 : K) ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0)
    (hs : a * b * (a + b) = n * h ^ 3 + c ^ 3)
    (hcut : cut (quad a b) (n * h ^ 3) c = 0) (hw : n * h ^ 3 ≠ c ^ 3)
    (hj : j = a ∨ j = b ∨ j = -(a + b)) :
    denom (quad a b) h c j ≠ 0 ∧
    (third (quad a b) (n * h ^ 3) c j / denom (quad a b) h c j) ^ 3 = n := by
  have h₀ : left a b c ^ 3 + right a b c ^ 3 = 0 := by
    rw [plane hs, coeff, hcut, mul_zero]
  have e := triple hs hj
  rw [mul_pow,mul_pow,← mul_add,h₀,mul_zero,zero_add] at e
  have hd : denom (quad a b) h c j ≠ 0 := by
    intro he
    have hz : third (quad a b) (n * h ^ 3) c j = 0 := by
      by_contra! hz
      apply pow_ne_zero 3 hz
      rw [e,he]
      ring
    unfold denom at he
    unfold third at hz
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) hc) hh)
      (sub_ne_zero.mpr hw)
    linear_combination h*hz - c*he
  exact ⟨hd, by rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 3 hd)]⟩

theorem different_labels {a b c n h i j : K}
    (h3 : (3 : K) ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) (hq : quad a b ≠ 0)
    (hs : a * b * (a + b) = n * h ^ 3 + c ^ 3)
    (hcut : cut (quad a b) (n * h ^ 3) c = 0) (hw : n * h ^ 3 ≠ c ^ 3)
    (hi : i = a ∨ i = b ∨ i = -(a + b)) (hj : j = a ∨ j = b ∨ j = -(a + b))
    (hij : i ≠ j) :
    let L := fun x => third (quad a b) (n * h ^ 3) c x / denom (quad a b) h c x
    (L i) ^ 3 = n ∧ (L j) ^ 3 = n ∧ L i ≠ L j := by
  obtain ⟨hdi,ei⟩ := label_aux h3 hc hh hs hcut hw hi
  obtain ⟨hdj,ej⟩ := label_aux h3 hc hh hs hcut hw hj
  refine ⟨ei,ej,?_⟩
  intro e
  have he := (div_eq_div_iff hdi hdj).mp e
  have he' := projection (quad a b) (n * h ^ 3) c h i j
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero 3 h3) hc) hh) hq) (sub_ne_zero.mpr hw)) (sub_ne_zero.mpr hij)
  linear_combination he - he'

#print axioms label_product
#print axioms distinct_roots
#print axioms different_labels

end ThreeCubesResearch.ICN.Line
