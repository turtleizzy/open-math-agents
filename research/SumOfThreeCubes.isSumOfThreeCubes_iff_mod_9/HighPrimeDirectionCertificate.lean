import Mathlib

/-! Soundness of the real and integral tests used in the finite catalog
of large prime chord directions. The numerical catalog is checked separately. -/
namespace ThreeCubesResearch.HighPrimeDirectionCertificate
open Finset
open scoped BigOperators

theorem real_cover (W : Fin 3 → Fin 3 → ℝ) (P y : Fin 3 → ℝ) (alpha : ℝ)
    (hp : 0 < ∑ i, P i ^ 2)
    (recover : ∀ i, P i = ∑ j, W i j * y j)
    (small : 3 * alpha * (∑ i, ∑ j, W i j ^ 2) < 1) :
    ∃ i, alpha * (∑ j, P j ^ 2) < y i ^ 2 := by
  let F := ∑ i, ∑ j, W i j ^ 2
  let E := ∑ j, y j ^ 2
  let N := ∑ j, P j ^ 2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have Nbound : N ≤ F * E := by
    dsimp [N,F,E]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [recover i]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W i) y
  by_contra! h
  have Ebound : E ≤ 3 * (alpha * N) := by
    dsimp [E]
    calc
      _ ≤ ∑ _i : Fin 3, alpha * N := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [nsmul_eq_mul]
  have forb := (mul_le_mul_of_nonneg_left Ebound hF)
  have strict := mul_lt_mul_of_pos_right small hp
  change (3*alpha*F)*N < 1*N at strict
  nlinarith only [Nbound,forb,strict]

theorem polar_positive (H q K m A N : ℝ) (hH : 0 < H) (hK : 0 < K) (hq : 0 ≤ q)
    (hN : 0 ≤ N) (size : K*q ≤ H) (bound : A ≤ H*N)
    (large : (12/K)*N < (m/H)^2) : 0 < m^2 - 12*q*A := by
  have hh := mul_lt_mul_of_pos_right large (sq_pos_of_pos hH)
  have hsq : (m/H)^2 * H^2 = m^2 := by field_simp
  rw [hsq] at hh
  have hh' := mul_lt_mul_of_pos_left hh hK
  have heq : K*((12/K)*N*H^2)=12*N*H^2 := by field_simp
  rw [heq] at hh'
  have c := mul_le_mul_of_nonneg_right size (mul_nonneg hH.le hN)
  have b := mul_le_mul_of_nonneg_left bound (mul_nonneg hK.le hq)
  have pos : 0<K*(m^2-12*q*A) := by nlinarith only [hh',c,b]
  exact (mul_pos_iff_of_pos_left hK).mp pos

theorem dual_certificate (Q d : ℤ) (dn : d≠0) (W P : Fin 3 → Fin 3 → ℤ) (v : Fin 3 → ℤ)
    (recover : ∀ i, d*v i = ∑ j, P i j * (∑ k, W j k*v k))
    (div : ∀ j, Q∣∑ k, W j k*v k) (small : ∀ j, abs (∑ k, W j k*v k) < abs Q) :
    ∀ i, v i=0 := by
  have zero (j : Fin 3) : (∑ k, W j k*v k)=0 := by
    by_contra hn
    have h := Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      (Int.natAbs_dvd_natAbs.mpr (div j)))
    have b : abs Q ≤ abs (∑ k, W j k*v k) := by simpa only [Int.natCast_natAbs] using h
    exact (not_lt_of_ge b) (small j)
  intro i
  have h : d*v i=0 := by simpa only [zero,mul_zero,Finset.sum_const_zero] using recover i
  exact (mul_eq_zero.mp h).resolve_left dn

#print axioms real_cover
#print axioms polar_positive
#print axioms dual_certificate
end ThreeCubesResearch.HighPrimeDirectionCertificate
