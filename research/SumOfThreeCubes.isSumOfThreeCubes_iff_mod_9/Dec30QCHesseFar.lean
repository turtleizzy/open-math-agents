import Dec30QCHesseTriangle

/-! Controlling input sums larger than twice the third coordinate. -/
namespace ThreeCubesResearch.QC

namespace Hesse

set_option maxHeartbeats 650000

private theorem far_large {A B M : ℤ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hm : 1 ≤ M)
    (h : 2*B ≤ A) (h₀ : 8*M ≤ B^3)
    (hw : 3*A^6*B^3 ≤ 9*A^3*(3*A*M*(M+B^3))+
      A^3*(4*B^6+10*B^3*M+13*M^2)+(B^3+M)^3) :
    A ≤ 8*M := by
  have h₁ : 4*B^6+10*B^3*M+13*M^2 ≤ 8*B^6 := by
    have h₂ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ B^3 by positivity)
    have h₃ := pow_le_pow_left₀ (show 0 ≤ 8*M by positivity) h₀ 2
    linarith only [h₂,h₃,show 0 ≤ B^6 by positivity]
  have h₂ : 8*B^6 ≤ A^3*B^3 := by
    rw [show 8*B^6=(2*B)^3*B^3 by ring]
    gcongr
  have h₃ : 8*B^9 ≤ A^6*B^3 := by
    calc
      _ ≤ (2*B)^6*B^3 := by linarith only [show 0 ≤ B^9 by positivity]
      _ ≤ _ := by gcongr
  have h₄ : 3*A^6*B^3 ≤ 54*A^4*M*B^3+2*A^6*B^3 := by
    apply hw.trans
    calc
      _ ≤ 9*A^3*(3*A*M*(B^3+B^3))+A^3*(A^3*B^3)+(B^3+B^3)^3 := by
        have ht := h₁.trans h₂
        have hx : M ≤ B^3 := by omega
        exact add_le_add (add_le_add (by gcongr)
          (mul_le_mul_of_nonneg_left ht (by positivity))) (by gcongr)
      _ ≤ _ := by linarith only [h₃]
  have h₅ : A^2 ≤ 54*M := by
    apply le_of_mul_le_mul_left _ (show 0 < A^4*B^3 by positivity)
    linarith only [h₄]
  apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (by positivity)
  nlinarith

private theorem far_small {A B M : ℤ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hm : 1 ≤ M)
    (h₀ : B^3 ≤ 8*M)
    (hw : A^6 ≤ 9*A^3*(3*A*M*(M+B^3))+
      A^3*(4*B^6+10*B^3*M+13*M^2)+(B^3+M)^3) :
    A ≤ 37*M := by
  have h₁ : B^6 ≤ (8*M)^2 := by rw [show B^6=(B^3)^2 by ring];gcongr
  have h₂ : A^6 ≤ 243*A^4*M^2+349*A^3*M^2+729*M^3 := by
    apply hw.trans
    calc
      _ ≤ 9*A^3*(3*A*M*(M+8*M))+A^3*(4*(8*M)^2+10*(8*M)*M+13*M^2)+(8*M+M)^3 := by
        gcongr
      _ = _ := by ring
  by_cases h : M ≤ A
  · have h₃ : M ≤ A^4 := h.trans (by
      simpa using pow_le_pow_right₀ ha (show 1 ≤ 4 by decide))
    have h₄ : A^3 ≤ A^4 := pow_le_pow_right₀ ha (by decide)
    have h₅ : A^2 ≤ 1321*M^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < A^4 by positivity)
      linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg M),
        mul_le_mul_of_nonneg_right h₄ (sq_nonneg M)]
    apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (by positivity)
    nlinarith
  · omega

theorem far_bound {n p q k : ℤ} (he : Level n p q k) (hn : n ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q)
    (hv : n+q^3 ≠ 0) (h : 2*|q| ≤ |p|) (hr : Return n p q k) :
    |p| ≤ 37*|n| := by
  have ha' := Int.one_le_abs hp
  have hb' := Int.one_le_abs hq
  have hm' := Int.one_le_abs hn
  have hw := (p_det he).trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (ret_abs hp hn hv hr) (by positivity : (0:ℤ) ≤ 9*|p|^3))
    _) _)
  by_cases h₀ : 8*|n| ≤ |q|^3
  · have h₁ : 3*|q|^3 ≤ |4*q^3+5*n| := by
      have ht := abs_sub (4*q^3+5*n) (5*n)
      rw [add_sub_cancel_right,abs_mul,abs_pow,abs_mul,
        abs_of_nonneg (show (0:ℤ) ≤ 4 by decide),
        abs_of_nonneg (show (0:ℤ) ≤ 5 by decide)] at ht
      omega
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ |p|^6 by positivity)
    rw [show |p|^6*(3*|q|^3)=3*|p|^6*|q|^3 by ring] at h₂
    have := far_large ha' hb' hm' h h₀ (h₂.trans hw)
    omega
  by_cases h₁ : 4*q^3+5*n = 0
  · have h₂ : p ∣ 9*q^3 := by
      refine ⟨10*p^2+15*q*k,?_⟩
      unfold Level at he
      linear_combination 5*he+h₁
    have h₃ := (show IsCoprime p (q^3) from hc.pow_right).dvd_of_dvd_mul_right h₂
    have := absolute (by decide : (9:ℤ) ≠ 0) h₃
    norm_num at this
    omega
  · have h₂ := mul_le_mul_of_nonneg_left (Int.one_le_abs h₁) (show 0 ≤ |p|^6 by positivity)
    rw [mul_one] at h₂
    exact far_small ha' hb' hm' (le_of_not_ge h₀) (h₂.trans hw)

#print axioms far_bound

end Hesse

end ThreeCubesResearch.QC
