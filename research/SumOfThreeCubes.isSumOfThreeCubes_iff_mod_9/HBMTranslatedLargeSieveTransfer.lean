import HBMTranslatedBilinear
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A finite partial-summation version of the analytic large-sieve transfer.
A grid transform satisfying Parseval controls perturbations, provided every
small cell contains at most M frequencies. The loss is independent of the
length of the grid when the variation of the perturbation is bounded. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLargeSieveTransfer
open Finset

theorem weighted_square {κ : Type*} [Fintype κ] (c z : κ → ℂ) (w : κ → ℝ)
    (wc : ∀ k, ‖c k‖≤w k) :
    ‖∑ k,c k*z k‖^2 ≤ (∑ k,w k)*∑ k,w k*‖z k‖^2 := by
  have wp (k) : 0≤w k := (norm_nonneg _).trans (wc k)
  have tri : ‖∑ k,c k*z k‖≤∑ k,w k*‖z k‖ :=
    (norm_sum_le ..).trans <| sum_le_sum fun k _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (wc k) (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => wp k)
    (fun k _ => mul_nonneg (wp k) (sq_nonneg _)) (fun _ _ => by ring_nf; rfl)

theorem cells {Ω G : Type*} [Fintype Ω] [Fintype G] [DecidableEq G] (tag : Ω→G)
    (M : ℕ) (hm : ∀ g,(univ.filter fun t => tag t=g).card≤M) (f : G→ℝ)
    (hf : ∀ g,0≤f g) :
    ∑ t,f (tag t) ≤ M*∑ g,f g := by
  classical
  calc
    _ = ∑ t,∑ g,if tag t=g then f g else 0 := by simp
    _ = ∑ g,∑ t,if tag t=g then f g else 0 := sum_comm
    _ = ∑ g,((univ.filter fun t => tag t=g).card : ℝ)*f g := by
      apply sum_congr rfl
      intro g _
      rw [← sum_filter]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hm g) (hf g)

theorem transfer {Ω G A K : Type*} [Fintype Ω] [Fintype G] [Fintype A] [Fintype K]
    [DecidableEq G] (tag : Ω→G) (M : ℕ)
    (hm : ∀ g,(univ.filter fun t => tag t=g).card≤M)
    (base : G→A→ℂ) (L : ℝ) (Lpos : 0≤L)
    (parseval : ∀ b : A→ℂ, (∑ g,‖∑ x,b x*base g x‖^2) ≤ L*∑ x,‖b x‖^2)
    (cut : K→A→ℂ) (hc : ∀ k x,‖cut k x‖≤1) (co : Ω→K→ℂ) (w : K→ℝ)
    (cw : ∀ t k,‖co t k‖≤w k) (wp : ∀ k,0≤w k)
    (phase : Ω→A→ℂ) (hp : ∀ t x,phase t x=base (tag t) x*(∑ k,co t k*cut k x))
    (a : A→ℂ) :
    (∑ t,‖∑ x,a x*phase t x‖^2) ≤ (M:ℝ)*(∑ k,w k)^2*L*∑ x,‖a x‖^2 := by
  let tr (k : K) (g : G) := ∑ x,(a x*cut k x)*base g x
  have ex (t) : (∑ x,a x*phase t x)=∑ k,co t k*tr k (tag t) := by
    simp_rw [hp,mul_sum,tr]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  have en (k) : (∑ t,‖tr k (tag t)‖^2) ≤ (M:ℝ)*L*∑ x,‖a x‖^2 := by
    apply (cells tag M hm (fun g => ‖tr k g‖^2) (fun _ => sq_nonneg _)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (parseval fun x => a x*cut k x).trans
    apply mul_le_mul_of_nonneg_left _ Lpos
    apply sum_le_sum
    intro x _
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hc k x) (norm_nonneg (a x))
  calc
    _ ≤ ∑ t,(∑ k,w k)*∑ k,w k*‖tr k (tag t)‖^2 := by
      apply sum_le_sum
      intro t _
      rw [ex]
      exact weighted_square _ _ _ (cw t)
    _ = (∑ k,w k)*∑ k,w k*∑ t,‖tr k (tag t)‖^2 := by
      rw [←mul_sum,sum_comm]
      simp_rw [mul_sum]
    _ ≤ (∑ k,w k)*∑ k,w k*((M:ℝ)*L*∑ x,‖a x‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun k _ => wp k)
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (en k) (wp k)
    _ = _ := by rw [←sum_mul];ring
#print axioms transfer
end ThreeCubesResearch.HBMTranslatedLargeSieveTransfer
