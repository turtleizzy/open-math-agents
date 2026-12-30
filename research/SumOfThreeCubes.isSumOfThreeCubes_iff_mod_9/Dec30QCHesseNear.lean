import Dec30QCHesseTriangle

/-! Comparing the quartic and sextic when the input sum is at most twice the third coordinate. -/
namespace ThreeCubesResearch.QC

namespace Hesse

set_option maxHeartbeats 580000

private theorem grow {x : ℤ} (h : 1 ≤ x) {i j : ℕ} (le : i ≤ j) :
    x^i ≤ x^j := pow_le_pow_right₀ h le

theorem near_products {A B K M : ℤ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hk : 1 ≤ K)
    (hm : 1 ≤ M) (h : A ≤ 2*B) (h₀ : M ≤ B)
    (h₁ : 3*A*B*K ≤ B^3+2*A^3+M) :
    A*(K*(3*K^3+13*K*A*B+3*M)) ≤ 166*B^4*K^2 ∧
    B^2*K^2+3*A^2*(A^2+2*B*K)+3*A*M ≤ 79*B^4*K^2 := by
  have hB : B ≤ B^2 := by simpa using grow hb (show 1 ≤ 2 by decide)
  have hB' : B ≤ B^3 := by simpa using grow hb (show 1 ≤ 3 by decide)
  have hK : K ≤ K^2 := by simpa using grow hk (show 1 ≤ 2 by decide)
  have hK' : 1 ≤ K^2 := hk.trans hK
  have hak : A*K ≤ 6*B^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 3*B by omega)
    calc
      3*B*(A*K) = 3*A*B*K := by ring
      _ ≤ B^3+2*A^3+M := h₁
      _ ≤ B^3+2*(2*B)^3+B^3 := by gcongr; omega
      _ = 3*B*(6*B^2) := by ring
  have h₃ : A*K^2 ≤ 36*B^4 := by
    calc
      A*K^2 ≤ A^2*K^2 := by gcongr; simpa using grow ha (show 1 ≤ 2 by decide)
      _ = (A*K)^2 := by ring
      _ ≤ (6*B^2)^2 := by gcongr
      _ = _ := by ring
  have h₄ : A^2*B ≤ 4*B^4 := by
    calc
      A^2*B ≤ (2*B)^2*B^2 := by gcongr
      _ = _ := by ring
  have h₅ : A*M ≤ 2*B^4 := by
    calc
      A*M ≤ (2*B^2)*B^2 := by gcongr <;> omega
      _ = _ := by ring
  constructor
  · calc
      _ = 3*(A*K^2)*K^2+13*(A^2*B)*K^2+3*(A*M)*K := by ring
      _ ≤ 3*(36*B^4)*K^2+13*(4*B^4)*K^2+3*(2*B^4)*K^2 := by gcongr
      _ = _ := by ring
  · have h₆ : A^2 ≤ 4*B^2*K^2 := by
      calc
        A^2 ≤ (2*B)^2 := by gcongr
        _ = 4*B^2*1 := by ring
        _ ≤ _ := by gcongr
    have h₇ : 3*A*M ≤ 3*(2*B^4)*K^2 := by
      rw [mul_assoc 3 A]
      calc
        _ = 3*(A*M)*1 := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ B^4*K^2+3*(2*B)^2*(4*B^2*K^2+2*B^2*K^2)+3*(2*B^4)*K^2 := by
        have hB₄ : B^2 ≤ B^4 := grow hb (by decide)
        gcongr
      _ = _ := by ring

private theorem F_zero_size {A B K M : ℤ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hk : 1 ≤ K) (hm : 1 ≤ M) (h₀ : M ≤ B)
    (h₁ : K ≤ 3*M) (h₂ : 13*K*A*B ≤ 3*M+3*K^3)
    (h₃ : B^3 ≤ M+2*A^3+3*A*B*K) : B ≤ 82*M := by
  have hM : M ≤ M^2 := by simpa using grow hm (show 1 ≤ 2 by decide)
  have h₄ : A ≤ 3*M := by
    apply le_of_mul_le_mul_left _ (show 0 < 13*K*M by positivity)
    calc
      _ ≤ 13*K*B*A := by gcongr
      _ = 13*K*A*B := by ring
      _ ≤ 3*M+3*K^3 := h₂
      _ = 3*M*1+3*K^2*K := by ring
      _ ≤ 3*M^2*K+3*(3*M)^2*K := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ M^2*K by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < B^2 by positivity)
  have hB : 1 ≤ B^2 := by simpa using grow hb (show 0 ≤ 2 by decide)
  calc
    _ = B^3 := by ring
    _ ≤ M+2*A^3+3*A*B*K := h₃
    _ = M*1+2*A*A^2+3*A*B*K := by ring
    _ ≤ M*B^2+2*(3*M)*(3*B)^2+3*(3*M)*B*(3*B) := by gcongr <;> omega
    _ = _ := by ring

theorem F_zero {n p q k : ℤ} (he : Level n p q k) (hn : n ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hk : k ≠ 0) (hf : F n p q k=0) :
    |q| ≤ 82*|n| := by
  by_cases h₀ : |n| ≤ |q|
  · have h₁ := (mul_eq_zero.mp hf).resolve_left hk
    have h₂ : k ∣ 3*n := ⟨3*k^2+13*p*q,by linear_combination -h₁⟩
    refine F_zero_size (Int.one_le_abs hp) (Int.one_le_abs hq)
      (Int.one_le_abs hk) (Int.one_le_abs hn) h₀ ?_ ?_ (q_triangle he)
    · have h := absolute (show 3*n ≠ 0 by positivity) h₂
      rwa [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 3 by decide)] at h
    · have h := abs_sub (3*n) (3*k^3)
      rw [show 3*n-3*k^3=13*k*p*q by linear_combination -h₁] at h
      simpa only [abs_mul,abs_pow,abs_of_nonneg (show (0:ℤ) ≤ 13 by decide),
        abs_of_nonneg (show (0:ℤ) ≤ 3 by decide)] using h
  · have := abs_nonneg n
    omega

theorem near_bound {n p q k C : ℤ} (he : Level n p q k) (hn : n ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hk : k ≠ 0) (hC : 0 < C)
    (h : |p| ≤ 2*|q|) (hd : det n p q k ∣ C*F n p q k) :
    |q| ≤ 166*C+82*|n| := by
  have ha' := Int.one_le_abs hp
  have hb' := Int.one_le_abs hq
  have hk' := Int.one_le_abs hk
  have hm' := Int.one_le_abs hn
  by_cases h₀ : |n| ≤ |q|
  · by_cases hf : F n p q k=0
    · have := F_zero he hn hp hq hk hf
      omega
    obtain ⟨h₁,h₂⟩ := near_products ha' hb' hk' hm' h h₀ (k_triangle he)
    have h₃ : |det n p q k| ≤ C*|F n p q k| := by
      have hh := absolute (show C*F n p q k ≠ 0 by positivity) hd
      rwa [abs_mul,abs_of_pos hC] at hh
    have h₄ : |p| * |det n p q k| ≤ C*(166*|q|^4*|k|^2) := by
      calc
        _ ≤ |p| * (C*|F n p q k|) := by gcongr
        _ = C*(|p| * |F n p q k|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (F_triangle n p q k) (abs_nonneg _)).trans h₁) hC.le
    have hb : 0 < |q|^4*|k|^2 := by positivity
    apply le_of_mul_le_mul_left _ hb
    calc
      _ = |q|^5*|k|^2 := by ring
      _ ≤ _ := q_det he
      _ ≤ C*(166*|q|^4*|k|^2)+(79*|q|^4*|k|^2)*|n| :=
        add_le_add h₄ (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
      _ ≤ _ := by nlinarith only [show 0 ≤ (|q|^4*|k|^2)*|n| by positivity]
  · omega

#print axioms near_bound
#print axioms F_zero
#print axioms near_products

end Hesse

end ThreeCubesResearch.QC
