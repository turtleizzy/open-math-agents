import Dec27TransferCleanNear
import Dec27Transfer

/-! The primitive approximation theorem for signed levels. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

/-- For each admissible nonzero level, one sign works for all finite
prescriptions. One cofactor then works at all relative tolerances and heights. -/
theorem primitive_approximation {n : ℤ} (ne : n≠0)
    (hn : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ P M : ℕ, 0<M →
      ∃ d : ℤ, 0<d ∧ ∀ T L : ℤ, 1≤T →
        ∃ Y X Z : ℤ, L<Y ∧ Y^3-s*n=d*(X^2-X*Z+Z^2) ∧
          X+Z ≡ d [ZMOD M] ∧ T^2*(X+Z-d)^2≤X^2-X*Z+Z^2 ∧
          IsCoprime X Z ∧ IsCoprime d (X^2-X*Z+Z^2) ∧
          ∀ p : ℕ, p.Prime → (p:ℤ)∣Y^3-s*n → P<p ∧ p%3=1 := by
  obtain ⟨s,hs,h⟩ := orient hn
  refine ⟨s,hs,?_⟩
  intro P M hm
  obtain ⟨Q,N,le,dv,r⟩ := enlarge (mul_ne_zero (show s≠0 by omega) ne) P M hm
  obtain ⟨d,hd,w⟩ := clean_approx r h
  refine ⟨d,hd.pos,?_⟩
  intro T L ht
  have hp := hd.pos
  obtain ⟨Y,hy,C,e,hc⟩ := w (T*(d+1)) L (by nlinarith)
  have ha := Int.add_one_le_iff.mpr (abs_pos.mpr (e.toMarked.nonzero r))
  have h1 : |ell C-d| ≤ |(d+1)*ell C| := by
    rw [abs_mul,abs_of_pos (show 0<d+1 by omega)]
    apply (abs_sub _ _).trans
    rw [abs_of_pos hp]
    nlinarith
  rw [mul_pow,mul_assoc,←mul_pow] at hc
  have h2 := (mul_le_mul_of_nonneg_left (sq_le_sq.mpr h1) (sq_nonneg T)).trans hc
  refine ⟨Y,C.re,C.im,hy,?_⟩
  rw [←norm_formula]
  refine ⟨e.eq,e.mark.of_dvd (by exact_mod_cast dv),h2,e.primitive.coords,e.coprime,?_⟩
  intro p pp pd
  obtain ⟨gt,sp,_⟩ := e.input.residual.prime p pp pd
  exact ⟨le.trans_lt gt,sp⟩

#print axioms primitive_approximation

end ThreeCubesResearch.ResidualTransfer
