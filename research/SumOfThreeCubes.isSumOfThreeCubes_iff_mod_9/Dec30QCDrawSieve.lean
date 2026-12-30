import Dec30QCDrawScore

/-! Independent rows and a finite union bound over the possible radicals. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {X : Type} [Fintype X] {ρ t H : ℝ} {M R : ℕ}

theorem moment (M : ℕ) (t : ℝ) (hr : 0 < R) (F : X → ℝ)
    (p : ∀ x, 0 ≤ F x)
    (b : ∑ x, F x ≤ 2 * Fintype.card X * (R:ℝ)^ρ) :
    ∑ f : Fin M → X, (∏ i, F (f i)) / (R:ℝ)^t ≤
      (Fintype.card X:ℝ)^M * 2^M * (R:ℝ)^(ρ*M-t) := by
  have h : (∑ x, F x)^M = ∑ f : Fin M → X, ∏ i, F (f i) := by
    simpa only [Fintype.piFinset_univ] using sum_pow' univ F M
  rw [← sum_div,← h]
  apply (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun x _ => p x) b M) (by positivity)).trans
  rw [Real.rpow_sub (by positivity),Real.rpow_mul_natCast (by positivity),mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem choose_one [Nonempty X] (g : X → ℝ)
    (h : ∑ x, g x < (Fintype.card X:ℝ)*H) : ∃ x, g x < H := by
  by_contra! e
  have f := sum_le_sum (s:=univ) (f:=fun _ => H) (g:=g) (fun x _ => e x)
  simp only [sum_const,card_univ,nsmul_eq_mul] at f
  exact h.not_ge f

theorem sieve (margin : 1 + ρ*M < t) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (X : Type) [Fintype X] [Nonempty X] (U : Finset ℕ)
      (F : ℕ → X → ℝ), (∀ R ∈ U, 0 < R) → (∀ R ∈ U, ∀ x, 0 ≤ F R x) →
      (∀ R ∈ U, ∑ x, F R x ≤ 2 * Fintype.card X * (R:ℝ)^ρ) →
      ∃ f : Fin M → X, ∀ R ∈ U, (∏ i, F R (f i)) < H*(R:ℝ)^t := by
  obtain ⟨C,hc,p⟩ := peak (a:=ρ*M-t) (by linarith)
  let H := 2^M*C+1
  have high : 2^M*C < H := by unfold H; linarith
  refine ⟨H,le_add_of_nonneg_left (by positivity),?_⟩
  intro X _ _ U F hr fp fb
  let g (f : Fin M → X) (R : ℕ) := (∏ i, F R (f i))/(R:ℝ)^t
  have z : ∑ f, ∑ R ∈ U, g f R < (Fintype.card (Fin M → X):ℝ)*H := by
    rw [Fintype.card_pi_const,Nat.cast_pow,sum_comm]
    have u : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
    calc
      _ ≤ ∑ R ∈ U, (Fintype.card X:ℝ)^M * 2^M * (R:ℝ)^(ρ*M-t) :=
        sum_le_sum fun R e => moment M t (hr R e) (F R) (fp R e) (fb R e)
      _ = _ := (mul_sum ..).symm
      _ ≤ (Fintype.card X:ℝ)^M * 2^M * C := mul_le_mul_of_nonneg_left (p U) (by positivity)
      _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left high (by positivity)
  obtain ⟨f,hf⟩ := choose_one _ z
  refine ⟨f,fun R e => ?_⟩
  have gp (r) (u : r ∈ U) : 0 ≤ g f r :=
    div_nonneg (prod_nonneg fun _ _ => fp r u _) (by positivity)
  have hR := hr R e
  exact (div_lt_iff₀ (by positivity)).mp ((single_le_sum gp e).trans_lt hf)

#print axioms sieve

end Draw

end ThreeCubesResearch.QC
