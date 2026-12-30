import Mathlib

/-! Three simultaneous rational graph laws and their coefficient determinant. -/
namespace ThreeCubesResearch.IX.Spacing

open Polynomial Matrix Finset

/-- In the affine chart choose infinity off the first cross and take
the degree of the multiplier of the third pair below that cross degree. -/
theorem independent {K : Type*} [Field K]
    {A B D E F G u v w : K[X]}
    (hc : IsCoprime (A*E-B*D) (B*G-F*E))
    (hw : w.natDegree < (A*E-B*D).natDegree)
    (h1 : u*A+v*B+w*F = 0) (h2 : u*D+v*E+w*G = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have he : u * (A*E-B*D) = (B*G-F*E)*w := by
    linear_combination E*h1 - B*h2
  have ht : (A*E-B*D) ∣ w := hc.dvd_of_dvd_mul_left ⟨u, by rw [← he, mul_comm]⟩
  have hw0 : w = 0 := by
    by_contra hne
    exact hw.not_ge (natDegree_le_of_dvd ht hne)
  have hn : A*E-B*D ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hw
    omega
  rw [hw0, mul_zero] at he
  have hu := (mul_eq_zero.mp he).resolve_right hn
  have hv : v*(A*E-B*D) = 0 := by
    rw [hw0] at h1 h2
    linear_combination A*h2 - D*h1
  exact ⟨hu, (mul_eq_zero.mp hv).resolve_right hn, hw0⟩

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Congruence of the numerator block to a fixed linear image of the
denominator block. -/
theorem congruence
    (A : Matrix m (m ⊕ n) ℤ) (D : Matrix n (m ⊕ n) ℤ) (L : Matrix m n ℤ)
    (q : ℤ) (h : ∀ i j, q ∣ (A - L*D) i j) :
    q ^ Fintype.card m ∣ (Matrix.fromRows A D).det := by
  let W := Matrix.fromBlocks (1 : Matrix m m ℤ) (-L) 0 (1 : Matrix n n ℤ)
  have hw : W.det = 1 := by simp [W]
  have hm : W * Matrix.fromRows A D = Matrix.fromRows (A - L*D) D := by
    simp [W, Matrix.fromBlocks_mul_fromRows, sub_eq_add_neg]
  rw [← one_mul (Matrix.fromRows A D).det, ← hw, ← Matrix.det_mul, hm, Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let f := Sum.elim (fun _ : m => q) (fun _ : n => (1:ℤ))
  have he : (∏ i, f (σ i)) = q ^ Fintype.card m := by
    rw [Equiv.prod_comp σ, Fintype.prod_sum_type]
    simp [f]
  rw [← he]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  cases σ i with
  | inl j => exact h j i
  | inr j => exact one_dvd _

#print axioms independent
#print axioms congruence


theorem determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (r c : ι → ℤ)
    (hb : ∀ i j, |M i j| ≤ r i * c j) :
    |M.det| ≤ Fintype.card (Equiv.Perm ι) • ((∏ i, r i) * ∏ j, c j) := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro σ _
  rw [abs_mul]
  have hu : |((↑(Equiv.Perm.sign σ) : ℤ) : ℤ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hx|hx <;> simp [hx]
  rw [Int.cast_id, hu, one_mul, Finset.abs_prod,
      ← Equiv.prod_comp σ r, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hb _ _)

theorem scale {h E W D a b c t u : ℝ}
    (_hh : 0 < h) (hE : 0 ≤ E) (hd : 1 ≤ D)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ha' : a ≤ D) (hb' : b ≤ D) (hc' : c ≤ D)
    (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hm : W = a+b-1)
    (hleft : h/4 ≤ W * ((c/2-1/4)*E-t))
    (hright : (h+E)/4 ≤ (b+c-1) * ((a/2+1/4)*E-u)) :
    h ≤ (2*D-1)^2 * E ∧ h+E ≤ (2*D-1)*(2*D+1)*E := by
  have h1 : W * ((c/2-1/4)*E-t) ≤ (2*D-1)*((D/2-1/4)*E) := by
    have hx : (c/2-1/4)*E-t ≤ (D/2-1/4)*E := by nlinarith
    have hy : 0 ≤ (D/2-1/4)*E := mul_nonneg (by linarith) hE
    exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ W by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hy)
  have h2 : (b+c-1) * ((a/2+1/4)*E-u) ≤ (2*D-1)*((D/2+1/4)*E) := by
    have hx : (a/2+1/4)*E-u ≤ (D/2+1/4)*E := by nlinarith
    have hy : 0 ≤ (D/2+1/4)*E := mul_nonneg (by linarith) hE
    exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ b+c-1 by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hy)
  constructor <;> linarith

#print axioms determinant_bound
#print axioms scale

end ThreeCubesResearch.IX.Spacing
