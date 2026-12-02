import HBMTranslatedPrimitiveTriples
import HBMTranslatedDivisorTail
import HBMTranslatedDivisorBound

/-! The large-common-divisor tail in the low-denominator estimate. The
coefficient array is arbitrary: its actual mean square is the only input. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPrimitiveTripleTail
open Finset HBMTranslatedPrimitiveTriples

theorem square_tail {B D : ℕ} (dp : 0<D) (U : Finset Vec) (nz : ∀ v∈U,v≠0)
    (bv : ∀ v∈U,∀ i,(v i).natAbs≤B) :
    (∑ v ∈ U,((remainder D v).natAbs:ℝ)^2)≤6912*(B:ℝ)^3/D := by
  classical
  have into (v) (hv : v∈U) : content v∈Icc 1 B := mem_Icc.2 (content_bounds (nz _ hv) (bv _ hv))
  rw [←sum_fiberwise_of_maps_to into]
  let F (h : ℕ) := 6912*(B:ℝ)^3*(1/(h:ℝ)^2)
  calc
    _ ≤ ∑ h ∈ Icc 1 B,if D<h then F h else 0 := by
      apply sum_le_sum
      intro h hh
      have hp : 0<h := (mem_Icc.1 hh).1
      have hb := (mem_Icc.1 hh).2
      let s := U.filter fun v => content v=h
      by_cases ht : D<h
      swap
      · rw [if_neg ht]
        apply sum_nonpos
        intro v hv
        have t := remainder_bound D v
        rw [(mem_filter.1 hv).2,if_neg ht] at t
        simp [Nat.eq_zero_of_le_zero t]
      rw [if_pos ht]
      have count := box_count s hp (fun v hv => bv _ (mem_filter.1 hv).1)
        (fun v hv => (mem_filter.1 hv).2 ▸ dvd_refl h)
      have hk : 1≤B/h := Nat.div_pos hb hp
      have hj : 2*(B/h)+1≤3*(B/h) := by omega
      have count' : (s.card:ℝ)≤(3*((B:ℝ)/h))^3 := by
        have hnat := count.trans (Nat.pow_le_pow_left hj 3)
        apply (show (s.card:ℝ)≤(3*(B/h:ℕ):ℝ)^3 by exact_mod_cast hnat).trans
        gcongr
        apply (le_div_iff₀ (by exact_mod_cast hp : (0:ℝ)<h)).2
        exact_mod_cast Nat.div_mul_le_self B h
      have tau : (h.divisors.card:ℝ)^2≤256*h := by
        exact_mod_cast HBMTranslatedDivisorBound.tau_pow (k:=2) hp.ne' (by decide)
      calc
        _ ≤ ∑ _v ∈ s,(h.divisors.card:ℝ)^2 := by
          apply sum_le_sum
          intro v hv
          have e := remainder_bound D v
          rw [(mem_filter.1 hv).2,if_pos ht] at e
          exact_mod_cast Nat.pow_le_pow_left e 2
        _ = (s.card:ℝ)*(h.divisors.card:ℝ)^2 := by simp
        _ ≤ (3*((B:ℝ)/h))^3*(256*h) := mul_le_mul count' tau (sq_nonneg _) (by positivity)
        _ = F h := by dsimp only [F]; field_simp [(Nat.cast_pos (α:=ℝ).2 hp).ne'];ring
    _ = 6912*(B:ℝ)^3*∑ h ∈ Ioc D B,1/(h:ℝ)^2 := by
      rw [←sum_filter,mul_sum]
      have eq : (Icc 1 B).filter (fun h => D<h)=Ioc D B := by ext; simp;omega
      rw [eq]
    _ ≤ _ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (HBMTranslatedDivisorTail.tail dp B)
        (show 0≤6912*(B:ℝ)^3 by positivity)

theorem tail_norm {B D : ℕ} (dp : 0<D) (U : Finset Vec) (nz : ∀ v∈U,v≠0)
    (bv : ∀ v∈U,∀ i,(v i).natAbs≤B) (a : Vec→ℂ) :
    ‖∑ v ∈ U,(remainder D v:ℂ)*a v‖≤
      Real.sqrt (6912*(B:ℝ)^3/D)*Real.sqrt (∑ v ∈ U,‖a v‖^2) := by
  apply (norm_sum_le ..).trans
  simp only [norm_mul,Complex.norm_intCast]
  have eq (v) : |(remainder D v:ℝ)|=((remainder D v).natAbs:ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs]
  simp_rw [eq]
  apply (Real.sum_mul_le_sqrt_mul_sqrt U _ _).trans
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (square_tail dp U nz bv)) (Real.sqrt_nonneg _)

#print axioms tail_norm
end ThreeCubesResearch.HBMTranslatedPrimitiveTripleTail
