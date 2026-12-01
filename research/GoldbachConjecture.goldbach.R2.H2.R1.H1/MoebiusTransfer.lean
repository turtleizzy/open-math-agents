import ConvolutionTail
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Two exact harmonic convolution identities. They permit an estimate for
the harmonic Möbius sum to be deduced from a harmonic von Mangoldt error. -/
namespace OMA.GoldbachMainTerm
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def ordinaryMu (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N,(μ d : ℝ)/d

noncomputable def ordinaryMuLog (N : ℕ) : ℝ :=
  -∑ d ∈ Ioc 0 N,(μ d : ℝ)/d*Real.log d

noncomputable def harmonicMangoldt (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d

noncomputable def harmonicWeight (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, 1/(d:ℝ)

private noncomputable def muLogWeight : ArithmeticFunction ℝ :=
  ⟨fun n => (μ n : ℝ)*Real.log n,by simp⟩

private theorem muLogWeight_eq : muLogWeight = (μ : ArithmeticFunction ℝ)*(-ArithmeticFunction.vonMangoldt) := by
  have h : muLogWeight * ArithmeticFunction.zeta = -ArithmeticFunction.vonMangoldt := by
    ext n
    rw [coe_mul_zeta_apply]
    exact sum_moebius_mul_log_eq
  rw [← h,mul_comm,mul_assoc,coe_zeta_mul_coe_moebius,mul_one]

private theorem harmonic_convolution_sum (f g : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ d ∈ Ioc 0 N,(f*g) d / d =
      ∑ a ∈ Ioc 0 N, f a/a * ∑ b ∈ Ioc 0 (N/a), g b/b := by
  calc
    _ = ∑ d ∈ Ioc 0 N, ∑ z ∈ d.divisorsAntidiagonal, (f z.1/z.1)*(g z.2/z.2) := by
      apply sum_congr rfl
      intro d hd
      rw [mul_apply,sum_div]
      apply sum_congr rfl
      intro z hz
      rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1,Nat.cast_mul]
      ring
    _ = _ := by
      rw [sum_factor_pairs N (fun a b => (f a/a)*(g b/b))]
      simp only [mul_sum]

theorem ordinaryMuLog_eq_mangoldt (N : ℕ) :
    ordinaryMuLog N = ∑ d ∈ Ioc 0 N, (μ d : ℝ)/d * harmonicMangoldt (N/d) := by
  have h := harmonic_convolution_sum (μ : ArithmeticFunction ℝ) (-ArithmeticFunction.vonMangoldt) N
  rw [← muLogWeight_eq] at h
  simp only [ArithmeticFunction.neg_apply,neg_div,sum_neg_distrib,mul_neg] at h
  change (∑ d ∈ Ioc 0 N, muLogWeight d / d) =
    -(∑ d ∈ Ioc 0 N,(μ d:ℝ)/d*∑ j ∈ Ioc 0 (N/d),ArithmeticFunction.vonMangoldt j/j) at h
  unfold ordinaryMuLog harmonicMangoldt
  rw [← neg_neg (∑ d ∈ Ioc 0 N,(μ d : ℝ)/d * ∑ j ∈ Ioc 0 (N/d),ArithmeticFunction.vonMangoldt j/j), ← h]
  congr 1
  apply sum_congr rfl
  intro d _
  change _ = (μ d : ℝ)*Real.log d/d
  ring

theorem log_mul_ordinaryMu (N : ℕ) :
    Real.log N * ordinaryMu N = ∑ d ∈ Ioc 0 N, (μ d : ℝ)/d *
      (Real.log ((N:ℝ)/d)-harmonicMangoldt (N/d)) := by
  simp only [mul_sub,sum_sub_distrib,← ordinaryMuLog_eq_mangoldt]
  unfold ordinaryMu ordinaryMuLog
  rw [sub_neg_eq_add,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdp := (mem_Ioc.mp hd).1
  have hN := hdp.trans_le (mem_Ioc.mp hd).2
  rw [Real.log_div (by exact_mod_cast hN.ne') (by exact_mod_cast hdp.ne')]
  ring

theorem harmonic_ordinaryMu_eq_one {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ Ioc 0 N, (μ d : ℝ)/d * harmonicWeight (N/d) = 1 := by
  have h := harmonic_convolution_sum (μ : ArithmeticFunction ℝ) ArithmeticFunction.zeta N
  rw [coe_moebius_mul_coe_zeta] at h
  have hz (k : ℕ) : ∑ d ∈ Ioc 0 k,(ArithmeticFunction.zeta d : ℝ)/d = harmonicWeight k := by
    apply sum_congr rfl
    intro d hd
    simp [zeta_apply, (mem_Ioc.mp hd).1.ne']
  change (∑ d ∈ Ioc 0 N, (1 : ArithmeticFunction ℝ) d / d) =
    ∑ a ∈ Ioc 0 N, (μ a:ℝ)/a * ∑ b ∈ Ioc 0 (N/a), (ArithmeticFunction.zeta b : ℝ)/b at h
  simp only [hz] at h
  rw [← h]
  calc
    _ = ∑ d ∈ Ioc 0 N, if d=1 then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro d _
      by_cases hd : d=1 <;> simp [one_apply,hd]
    _ = 1 := by simp [hN.ne']

theorem smoothed_ordinaryMu_error {N : ℕ} (hN : 0 < N) :
    (Real.log N * ordinaryMu N + ordinaryMuLog N) - 1 =
      ∑ d ∈ Ioc 0 N, (μ d : ℝ)/d * (Real.log ((N:ℝ)/d)-harmonicWeight (N/d)) := by
  rw [← harmonic_ordinaryMu_eq_one hN]
  unfold ordinaryMu ordinaryMuLog
  rw [mul_sum,← sub_eq_add_neg,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [Real.log_div (by exact_mod_cast hN.ne') (by exact_mod_cast (mem_Ioc.mp hd).1.ne')]
  ring

#print axioms log_mul_ordinaryMu
#print axioms smoothed_ordinaryMu_error
end OMA.GoldbachMainTerm
