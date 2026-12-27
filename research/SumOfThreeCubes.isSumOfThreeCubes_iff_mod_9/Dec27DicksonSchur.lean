import Dec27DicksonSeed
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.Roots

/-! Large prime divisors of the side polynomial in a sextic chart. -/

namespace ThreeCubesResearch.Dickson
open NormGrid Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/mo-285137.R1.lean#L45-L110 (via LTS Wiki)
lemma schur (g : Polynomial Int) (hg : 1 ≤ g.natDegree) (N : Nat) :
    ∃ q : Nat, q.Prime ∧ N < q ∧ ∃ a : Int, (q : Int) ∣ g.eval a := by
  have hb : ∃ b : Int, g.eval b ≠ 0 := by
    by_contra! hh
    have hz := Polynomial.zero_of_eval_zero g hh
    simp [hz] at hg
  obtain ⟨b, hb⟩ := hb
  let c := g.eval b
  let F : Int := (N.factorial : Int)
  have hc : c ≠ 0 := hb
  have hF : F ≠ 0 := by
    dsimp [F]
    exact_mod_cast Nat.factorial_ne_zero N
  let P : Polynomial Int := g.comp (C (c * F) * X + C b)
  have hP : 1 ≤ P.natDegree := by
    dsimp [P]
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul_X _ (mul_ne_zero hc hF), mul_one]
    exact hg
  have hx : ∃ x : Int, P.eval x ≠ c ∧ P.eval x ≠ -c := by
    by_contra! hh
    have hz : (P - C c) * (P + C c) = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro x
      by_cases he : P.eval x = c
      · simp [he]
      · simp [hh x he]
    rcases mul_eq_zero.mp hz with hz | hz
    · have hp := sub_eq_zero.mp hz
      simp [hp] at hP
    · have hp : P = -C c := eq_neg_of_add_eq_zero_left hz
      simp [hp] at hP
  obtain ⟨x, hx₁, hx₂⟩ := hx
  let a := c * F * x + b
  have he : P.eval x = g.eval a := by simp [P, a]
  obtain ⟨k, hk⟩ := g.sub_dvd_eval_sub a b
  have hk' : g.eval a = c * (1 + F * x * k) := by
    change g.eval a - c = (a - b) * k at hk
    dsimp [a] at hk
    linear_combination hk
  let v : Int := 1 + F * x * k
  have hv : v.natAbs ≠ 1 := by
    intro hv
    have hv' := Int.natAbs_eq v
    rw [hv] at hv'
    rcases hv' with hv' | hv'
    · apply hx₁
      rw [he, hk']
      change c * v = c
      rw [hv']; simp
    · apply hx₂
      rw [he, hk']
      change c * v = -c
      rw [hv']; ring
  obtain ⟨q, hq, hqv⟩ := Nat.exists_prime_and_dvd hv
  have hqv' : (q : Int) ∣ v := Int.natCast_dvd.mpr hqv
  refine ⟨q, hq, ?_, a, ?_⟩
  · by_contra! hle
    have hd : (q : Int) ∣ F := by
      dsimp [F]
      exact_mod_cast Nat.dvd_factorial hq.pos hle
    have h1 := dvd_sub hqv' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd x) k)
    have h2 : (q : Int) ∣ (1 : Int) := by simpa [v] using h1
    have h3 : q ∣ 1 := by exact_mod_cast h2
    exact hq.ne_one (Nat.dvd_one.mp h3)
  · rw [hk']
    exact dvd_mul_of_dvd_right hqv' _

variable {n l t₀ : ℤ}

theorem Chart.bounds (c : Chart n l t₀) :
    0 < P n l ∧ 0 < L n l ∧ 0 < h n l := by
  have hn : 1 ≤ n^2 := by have := sq_pos_of_ne_zero c.ng; omega
  have hl := c.base
  have hr : 1 < r n l := by
    have h2 : 1 < l^3 := one_lt_pow₀ (by omega) (by decide)
    exact h2.trans_le (le_mul_of_one_le_left (by omega) hn)
  have hL : 0 < L n l := mul_pos (by omega) (by omega)
  exact ⟨by unfold P; omega,hL,mul_pos (by omega) hL⟩

noncomputable def polyB (n l : ℤ) : ℤ[X] :=
  N (C n) ⟨C (h n l)*X^2+C (u n l).r*X,C (u n l).s*X,1+C (u n l).t*X⟩

theorem evalB (n l t : ℤ) : (polyB n l).eval t = B n l t := by
  simp [polyB,N,B,side]

theorem Chart.primeB (c : Chart n l t₀) (N₀ : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N₀ < p ∧ ∃ t : ℤ, (p:ℤ) ∣ B n l t := by
  have nh := c.bounds.2.2.ne'
  have hd : (polyB n l).natDegree = 6 := by
    simp only [polyB,N]
    compute_degree <;> simp [nh]
  obtain ⟨p,pp,pl,t,hp⟩ := schur (polyB n l) (by omega) N₀
  exact ⟨p,pp,pl,t,by rwa [evalB] at hp⟩

#print axioms Chart.primeB
end ThreeCubesResearch.Dickson
