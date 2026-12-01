import Convolution

namespace OMA.GoldbachMainTerm

open ArithmeticFunction Finset

/-- Exchange the order of summation over all positive factor pairs with product at most D. -/
theorem sum_factor_pairs (D : ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ d ∈ Ioc 0 D, ∑ z ∈ d.divisorsAntidiagonal, w z.1 z.2) =
      ∑ r ∈ Ioc 0 D, ∑ j ∈ Ioc 0 (D/r), w r j := by
  let S := Ioc 0 D
  have hf (d : ℕ) (hd : d ∈ S) :
      d.divisorsAntidiagonal = (S ×ˢ S).filter (fun z => z.1*z.2=d) :=
    Nat.divisorsAntidiagonal_eq_prod_filter_of_le (mem_Ioc.mp hd).1.ne' (mem_Ioc.mp hd).2
  change (∑ d ∈ S, ∑ z ∈ d.divisorsAntidiagonal, w z.1 z.2) = _
  calc
    _ = ∑ d ∈ S, ∑ z ∈ (S ×ˢ S).filter (fun z => z.1*z.2=d), w z.1 z.2 :=
      sum_congr rfl (fun d hd => by rw [hf d hd])
    _ = ∑ z ∈ (S ×ˢ S).filter (fun z => z.1*z.2 ∈ S), w z.1 z.2 :=
      sum_fiberwise_eq_sum_filter (S ×ˢ S) S (fun z => z.1*z.2) (fun z => w z.1 z.2)
    _ = _ := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro r hr
      have hrp := (mem_Ioc.mp hr).1
      change (∑ j ∈ S, if r*j ∈ S then w r j else 0) = _
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [S, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hj,_⟩,_, upper⟩
        exact ⟨hj, (Nat.le_div_iff_mul_le hrp).mpr (by simpa only [mul_comm] using upper)⟩
      · rintro ⟨hj,hjr⟩
        have hjD := hjr.trans (Nat.div_le_self D r)
        have hmul := (Nat.le_div_iff_mul_le hrp).mp hjr
        exact ⟨⟨hj,hjD⟩,Nat.mul_pos hrp hj,by simpa only [mul_comm] using hmul⟩

noncomputable def coefficientSum (n D : ℕ) : ℝ := ∑ d ∈ Ioc 0 D, coefficient n d

noncomputable def mainTerm (n D : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 D, coefficient n d * (-Real.log d)

/-- This is the exact expression in the project's H1, for any integer cutoff. -/
theorem mainTerm_eq_project (n D : ℕ) :
    mainTerm n D =
      -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (d.totient : ℝ)) := by
  have hset : Ioc 0 D = Icc 1 D := by ext d; simp; omega
  rw [mainTerm,hset,sum_filter,← sum_neg_distrib]
  apply sum_congr rfl
  intro d _
  rw [coefficient_apply]
  split_ifs <;> ring

/-- The finite logarithm-weighted Dirichlet convolution, with an arbitrary pair of
arithmetic functions. All inner cutoffs use natural-number division. -/
theorem sum_logged_convolution (g f : ArithmeticFunction ℝ) (D : ℕ) :
    (∑ d ∈ Ioc 0 D, (g*f) d * (-Real.log d)) = ∑ r ∈ Ioc 0 D, g r *
      ((∑ j ∈ Ioc 0 (D/r), f j * (-Real.log j)) - Real.log r * ∑ j ∈ Ioc 0 (D/r), f j) := by
  calc
    _ = ∑ d ∈ Ioc 0 D, ∑ z ∈ d.divisorsAntidiagonal,
        g z.1 * f z.2 * (-Real.log (z.1*z.2 : ℕ)) := by
      apply sum_congr rfl
      intro d hd
      rw [mul_apply, sum_mul]
      apply sum_congr rfl
      intro z hz
      rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]
    _ = _ := by
      rw [sum_factor_pairs D (fun r j => g r * f j * (-Real.log (r*j : ℕ)))]
      apply sum_congr rfl
      intro r hr
      rw [mul_sum, ← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro j hj
      have hr' := (mem_Ioc.mp hr).1
      have hj' := (mem_Ioc.mp hj).1
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hr'.ne') (by exact_mod_cast hj'.ne')]
      ring

/-- Exact finite form of the positive-convolution identity, including D=0. -/
theorem mainTerm_convolution {b n : ℕ} (hb : b ∣ n) (D : ℕ) :
    mainTerm n D = ∑ r ∈ Ioc 0 D, extraKernel b n r *
      (mainTerm b (D/r) - Real.log r * coefficientSum b (D/r)) := by
  unfold mainTerm coefficientSum
  rw [coefficient_convolution hb, mul_comm (coefficient b)]
  exact sum_logged_convolution _ _ D

end OMA.GoldbachMainTerm
