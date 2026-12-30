import Dec30QCDrawPart
import Dec30QCDrawPower

/-! Weighted sums on a prescribed set of prime divisors have arbitrarily small power growth. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {a ε η : ℝ} {R k : ℕ}

theorem peak (ha : a < -1) : ∃ C : ℝ, 0 < C ∧
    ∀ s : Finset ℕ, (∑ n ∈ s, (n:ℝ)^a) ≤ C := by
  let K := ∑' n : ℕ, (n:ℝ)^a
  refine ⟨1+|K|,by positivity,fun s => ?_⟩
  have h : ∑ n ∈ s, (n:ℝ)^a ≤ K :=
    (Real.summable_nat_rpow.mpr ha).sum_le_tsum _ fun _ _ => by positivity
  linarith [le_abs_self K]

theorem compare_part {q : ℕ} (k : ℕ) (he : 0 < ε) (hq : 0 < q) :
    (q:ℝ)^(-ε) ≤ (part k q:ℝ)^((k:ℝ)*(-ε)) := by
  have p := part_pos k hq
  rw [Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.le_of_dvd hq (part_dvd k hq)) (by linarith)

theorem smooth_raw (hk : 0 < k) (he : 0 < ε) (hr : 0 < R) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ rad q ∣ R) :
    ∑ q ∈ s, (q:ℝ)^(-ε) ≤ ((R^k).divisors.card:ℝ) *
      ∑ u ∈ s.image (part k), (u:ℝ)^((k:ℝ)*(-ε)) := by
  let B := s.image (fun q => (rem k q,part k q))
  let T := (R^k).divisors ×ˢ (s.image (part k))
  have sub : B ⊆ T := by
    intro b hb
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨powerfree hk (hs q hq).1 (hs q hq).2, pow_ne_zero _ hr.ne'⟩,mem_image_of_mem _ hq⟩
  calc
    _ ≤ ∑ q ∈ s, (part k q:ℝ)^((k:ℝ)*(-ε)) := sum_le_sum fun q h =>
      compare_part k he (hs q h).1
    _ = ∑ b ∈ B, (b.2:ℝ)^((k:ℝ)*(-ε)) := by
      unfold B
      rw [sum_image (rem_pair_inj s k fun q h => (hs q h).1)]
    _ ≤ ∑ b ∈ T, (b.2:ℝ)^((k:ℝ)*(-ε)) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ = _ := by simp only [T,sum_product,sum_const,nsmul_eq_mul]

theorem smooth (he : 0 < ε) (ht : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℕ), 0 < R → ∀ s : Finset ℕ, (∀ q ∈ s, 0 < q ∧ rad q ∣ R) →
    ∑ q ∈ s, (q:ℝ)^(-ε) ≤ C * (R:ℝ)^η := by
  obtain ⟨k,h⟩ := exists_nat_gt (1/ε)
  have p : 0 < (k:ℝ) := lt_trans (by positivity) h
  have kp : 0 < k := by exact_mod_cast p
  obtain ⟨H,hH,t⟩ := peak (a:=(k:ℝ)*(-ε)) (by linarith [(div_lt_iff₀ he).mp h])
  obtain ⟨C,hC,d⟩ := loss_bound (show 0 < η/k by positivity)
  refine ⟨C*H,by positivity,?_⟩
  intro R hR s hs
  have rk : 0 < R^k := pow_pos hR _
  have small : ((R^k).divisors.card:ℝ) ≤ C*(R:ℝ)^η := by
    have b : (R^k).divisors.card ≤ loss (R^k) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    refine (Nat.cast_le.mpr b).trans ((d _ rk).trans ?_)
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ p.ne']
  apply (smooth_raw kp he hR s hs).trans
  calc
    _ ≤ (C*(R:ℝ)^η)*H := mul_le_mul small (t _) (sum_nonneg fun _ _ => by positivity)
      (by positivity)
    _ = _ := by ring

#print axioms peak
#print axioms smooth

end Draw

end ThreeCubesResearch.QC
