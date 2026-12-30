import Dec30SieveBound

/-! A comparison of Dirichlet series by their cumulative masses. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter Topology
open ArithmeticFunction ArithmeticFunction.vonMangoldt
set_option maxHeartbeats 1200000

variable {C D : ℝ}

theorem partial_cmp {F G w : ℕ → ℝ} (l : ∀ n, ∑ i ∈ range n, F i ≤ ∑ i ∈ range n, G i)
    (a : Antitone w) (z : ∀ i, 0≤ w i) (n : ℕ) :
    ∑ i ∈ range n, w i*F i ≤ ∑ i ∈ range n, w i*G i := by
  have t (f : ℕ → ℝ) := Finset.sum_range_by_parts w f n
  simp only [smul_eq_mul] at t
  rw [t,t]
  apply sub_le_sub (mul_le_mul_of_nonneg_left (l _) (z _))
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonpos_left (l _) (sub_nonpos.mpr (a (Nat.le_succ i)))

def zeta (s : ℝ) := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^s

theorem partial_dirichlet {F : ℕ → ℝ} (b : 0≤ C)
    (v : ∀ n, ∑ i ∈ range n, F (i+1) ≤ C*n + D)
    {s : ℝ} (h : 1< s) (n : ℕ) :
    ∑ i ∈ range n, F (i+1)/((i+1:ℕ):ℝ)^s ≤ C*zeta s + D := by
  let w := fun i : ℕ => (1:ℝ)/((i+1:ℕ):ℝ)^s
  let G := fun i : ℕ => C + (if i=0 then D else 0)
  have k : ∀ m, ∑ i ∈ range m, F (i+1) ≤ ∑ i ∈ range m, G i := by
    rintro (_|m)
    · simp
    simpa [G,sum_add_distrib,mul_comm] using v (m+1)
  have a : Antitone w := by
    intro i j u
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ u) (by linarith))
  have z (i : ℕ) : 0≤ w i := by unfold w;positivity
  have t := partial_cmp (F:=fun i => F (i+1)) k a z n
  have m : ∑ i ∈ range n, w i ≤ zeta s := by
    have y := Real.summable_one_div_nat_rpow.mpr h
    rw [zeta,y.tsum_eq_zero_add,Nat.cast_zero,Real.zero_rpow (by linarith : s≠0),
      div_zero,zero_add]
    exact Summable.sum_le_tsum _ (fun i _ => z i) ((summable_nat_add_iff 1).mpr y)
  cases n with
  | zero =>
    have v0 := v 0
    simp only [sum_range_zero,Nat.cast_zero,mul_zero,zero_add] at v0 m ⊢
    exact add_nonneg (mul_nonneg b m) v0
  | succ n =>
    have q : ∑ i ∈ range (n+1), w i * G i = (∑ i ∈ range (n+1), w i)*C+D := by
      simp only [G,mul_add,Finset.sum_add_distrib,Finset.sum_mul, mul_ite,mul_zero,
        sum_ite_eq',mem_range,Nat.succ_pos,ite_true]
      simp [w]
    rw [q] at t
    refine le_trans (le_of_eq ?_) (t.trans (add_le_add ?_ le_rfl))
    · exact sum_congr rfl fun i _ => by unfold w; ring
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_right m b

#print axioms partial_dirichlet

end

end ThreeCubesResearch.Sieve
