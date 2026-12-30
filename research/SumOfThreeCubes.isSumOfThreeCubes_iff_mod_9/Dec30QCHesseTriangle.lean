import Dec30QCHesseTwo

/-! Two complementary absolute estimates from the Hesse equation. -/
namespace ThreeCubesResearch.QC

namespace Hesse

variable {n p q k : ℤ}

theorem absolute {a b : ℤ} (hb : b ≠ 0) (h : a ∣ b) : |a| ≤ |b| :=
  Int.le_of_dvd (abs_pos.mpr hb) ((abs_dvd_abs _ _).mpr h)

private theorem sum (a b c : ℤ) : |a+b+c| ≤ |a|+|b|+|c| :=
  (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

private theorem diff (a b c : ℤ) : |a+b-c| ≤ |a|+|b|+|c| :=
  (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)

theorem q_triangle (he : Level n p q k) :
    |q|^3 ≤ |n|+2*|p|^3+3*|p| *|q| *|k| := by
  unfold Level at he
  rw [← abs_pow,he]
  apply (sum n (2*p^3) (3*p*q*k)).trans
  simp only [le_refl,abs_mul,abs_pow,abs_of_nonneg (show (0:ℤ) ≤ 3 by decide),
    abs_of_nonneg (show (0:ℤ) ≤ 2 by decide)]

theorem k_triangle (he : Level n p q k) :
    3*|p| *|q| *|k| ≤ |q|^3+2*|p|^3+|n| := by
  have h : 3*p*q*k=q^3+(-(2*p^3))-n := by unfold Level at he;linarith
  have ht := diff (q^3) (-(2*p^3)) n
  rw [← h] at ht
  simpa only [abs_mul,abs_neg,abs_pow,abs_of_nonneg (show (0:ℤ) ≤ 3 by decide),
    abs_of_nonneg (show (0:ℤ) ≤ 2 by decide)] using ht

theorem F_triangle (n p q k : ℤ) :
    |F n p q k| ≤ |k| *(3*|k|^3+13*|k| *|p| *|q|+3*|n|) := by
  unfold F
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (diff (3*k^3) (13*k*p*q) (3*n)).trans
  simp only [le_refl,abs_mul,abs_pow,abs_of_nonneg (show (0:ℤ) ≤ 3 by decide),
    abs_of_nonneg (show (0:ℤ) ≤ 13 by decide)]

theorem q_det (he : Level n p q k) :
    |q|^5*|k|^2 ≤ |p| *|det n p q k|+
      (|q|^2*|k|^2+3*|p|^2*(|p|^2+2*|q| *|k|)+3*|p| *|n|)*|n| := by
  have h₁ : q^5*k^2=p*det n p q k+(q^2*k^2+3*p^2*(p^2+2*q*k)+3*p*n)*n := by
    unfold det
    unfold Level at he
    linear_combination q^2*k^2*he
  rw [← abs_pow,← abs_pow,← abs_mul,h₁]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  gcongr
  apply (sum _ _ _).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg (show (0:ℤ) ≤ 3 by decide)]
  gcongr
  apply (abs_add_le (p^2) (2*q*k)).trans
  simp only [le_refl,abs_mul,abs_pow,abs_of_nonneg (show (0:ℤ) ≤ 2 by decide)]

theorem p_det (he : Level n p q k) :
    |p|^6*|4*q^3+5*n| ≤ 9*|p|^3*|det n p q k|+
      |p|^3*(4*|q|^6+10*|q|^3*|n|+13*|n|^2)+(|q|^3+|n|)^3 := by
  have h₁ : p^6*(4*q^3+5*n)=9*p^3*det n p q k+
      p^3*(4*q^6+10*q^3*n+13*n^2)-(q^3-n)^3 := by
    rw [level_eq he]
    unfold det
    ring
  rw [← abs_pow,← abs_mul,h₁]
  apply (diff _ _ _).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg (show (0:ℤ) ≤ 9 by decide)]
  gcongr
  · apply (sum (4*q^6) (10*q^3*n) (13*n^2)).trans
    simp only [le_refl,abs_mul,abs_pow,abs_of_nonneg (show (0:ℤ) ≤ 4 by decide),
      abs_of_nonneg (show (0:ℤ) ≤ 10 by decide),abs_of_nonneg (show (0:ℤ) ≤ 13 by decide)]
  · apply (abs_sub (q^3) n).trans
    simp only [le_refl,abs_pow]

theorem ret_abs (hp : p ≠ 0) (hn : n ≠ 0) (hv : n+q^3 ≠ 0) (h : Return n p q k) :
    |det n p q k| ≤ 3*|p| *|n| *(|n|+|q|^3) := by
  apply (absolute (by positivity : 3*p*n*(n+q^3) ≠ 0) h).trans
  simp only [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 3 by decide)]
  gcongr
  apply (abs_add_le n (q^3)).trans
  simp only [le_refl,abs_pow]

#print axioms q_det
#print axioms p_det

end Hesse

end ThreeCubesResearch.QC
