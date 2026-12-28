import Dec27CRAmpMod
import Dec27CRAmpPell

/-! One-half power growth with the level prescribed to arbitrary
3-adic precision. -/

namespace ThreeCubesResearch.CubicReturn.Amp

def coeff (r j : ℤ) := 8*j^5*L r*(A r+3)*r^2
def bound (r j : ℤ) := (|level r j 0| + |coeff r j|)^2

theorem coeff_ne {r j : ℤ} (hr : r ≠ 0) (hj : j ≠ 0) : coeff r j ≠ 0 := by
  have h₁ : L r ≠ 0 := (positive hr).1.ne'
  have h₂ : A r + 3 ≠ 0 := by have := left hr; omega
  unfold coeff
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
    (pow_ne_zero _ hj)) h₁) h₂) (pow_ne_zero _ hr)

theorem grows {r j u : ℤ} (hr : r ≠ 0) (hu : |5*A r*j| < |u|) (v : ℤ) :
    (level r j u)^2 ≤ bound r j * |X r j u v + Y r j u v| := by
  have h₁ := (positive hr).2
  have hb : -27*r^2*(A r+3) ≥ 2 := by
    have ha : -(A r+3) ≥ 104 := by have := left hr; omega
    have h₂ : 1 ≤ r^2 := by have := sq_pos_of_ne_zero hr; omega
    nlinarith [mul_le_mul h₂ ha (by decide : (0:ℤ) ≤ 104) (sq_nonneg _)]
  have he : u^2 ≤ |X r j u v + Y r j u v| := by
    have hmul := mul_le_mul_of_nonneg_right hu.le (abs_nonneg u)
    rw [← abs_mul, ← sq, sq_abs] at hmul
    have hp := (neg_le_abs (5*A r*j*u)).trans hmul
    have hp' := mul_le_mul_of_nonneg_right hb (sq_nonneg u)
    apply le_trans _ (le_abs_self _)
    unfold X Y E
    linarith [show 0 ≤ r^4*j^2 by positivity, sq_nonneg u]
  have h₂ : 1 ≤ |u| := by have := abs_nonneg (5*A r*j); omega
  have hl : |level r j u| ≤ (|level r j 0|+|coeff r j|)*|u| := by
    rw [level_affine, add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) h₂) le_rfl
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs, mul_pow, sq_abs] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

def hit (n M g h : ℤ) : Prop :=
  ∃ x y z m : ℤ, m=x^3+y^3+z^3 ∧ m ≡ n [ZMOD M] ∧ h < m ∧ m^2 ≤ g*|x+y|

theorem amplify {r j u M n h : ℤ} (hr : r ≠ 0) (hj : j ≠ 0)
    (hM : 0 < M) (hh : 0 ≤ h) (he : ∃ v, conic r j u v = 0)
    (hn : level r j u ≡ n [ZMOD M]) :
    hit n M (bound r j) h ∧ hit (-n) M (bound r j) h := by
  obtain ⟨v,hv⟩ := he
  let B := h+|level r j 0|+|5*A r*j|
  obtain ⟨⟨w₁,hw₁,hs₁,_,hc₁⟩,⟨w₂,hw₂,hs₂,_,hc₂⟩⟩ :=
    both hr hj hM hv B (by unfold B; positivity)
  have pass {w y : ℤ} (hw : |5*A r*j| < |w|) (hs : w ≡ u [ZMOD M])
      (hc : conic r j w y = 0) :
      (h < level r j w → hit n M (bound r j) h) ∧
      (level r j w < -h → hit (-n) M (bound r j) h) := by
    have eq := identity r j w y
    rw [hc, mul_zero, add_zero] at eq
    have hm : level r j w ≡ n [ZMOD M] := by
      apply Int.ModEq.trans _ hn
      rw [level_affine, level_affine r j u]
      exact (Int.ModEq.refl _).add (hs.mul_left _)
    have hg := grows hr hw y
    constructor
    · exact fun ho => ⟨_,_,_,_,eq.symm,hm,ho,hg⟩
    · intro ho
      refine ⟨-X r j w y,-Y r j w y,-Z r j w,-level r j w,?_,hm.neg,by omega,?_⟩
      · linear_combination eq
      · rw [neg_sq, ← neg_add, abs_neg]
        exact hg
  have h0 := abs_nonneg (level r j 0)
  have h1 := abs_nonneg (5*A r*j)
  unfold B at hw₁ hw₂
  have up := pass (by have := le_abs_self w₁; omega) hs₁ hc₁
  have dn := pass (by have := neg_le_abs w₂; omega) hs₂ hc₂
  have hm := coeff_ne hr hj
  have lo := neg_le_abs (level r j 0)
  have hi := le_abs_self (level r j 0)
  have e1 : level r j w₁ = level r j 0 + coeff r j*w₁ := level_affine ..
  have e2 : level r j w₂ = level r j 0 + coeff r j*w₂ := level_affine ..
  rcases lt_or_gt_of_ne hm with hl|hl
  · have hu : coeff r j ≤ -1 := by omega
    exact ⟨dn.1 (by nlinarith),up.2 (by nlinarith)⟩
  · have hu : 1 ≤ coeff r j := by omega
    exact ⟨up.1 (by nlinarith),dn.2 (by nlinarith)⟩

/-- Every admissible level can be matched to arbitrary ternary precision
by levels of both signs of square-root size in the pair sum. -/
theorem ternary (n : ℤ) (ha : n % 9 ≠ 4) (hb : n % 9 ≠ 5) (k : ℕ) :
    ∃ g : ℤ, 0 < g ∧ ∀ h : ℤ, 0 ≤ h → hit n (3^k) g h ∧ hit (-n) (3^k) g h := by
  obtain ⟨r,j,hr,ht⟩ := Parameter.supply n ha hb k
  have hj := j_ne r j
  refine ⟨bound r (J r j),?_,?_⟩
  · have hp := abs_pos.mpr (coeff_ne hr hj)
    unfold bound
    positivity
  intro h hh
  have hp : (0:ℤ) < 3^k := by positivity
  have he : ∃ v, conic r (J r j) (U r j) v = 0 := ⟨_,seed r j⟩
  rcases ht with eq|eq
  · exact amplify hr hj hp hh he eq
  · simpa only [neg_neg, and_comm] using amplify hr hj hp hh he eq

#print axioms ternary

end ThreeCubesResearch.CubicReturn.Amp
