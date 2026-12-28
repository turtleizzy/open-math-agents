import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

/-!
Divisor pairing and the positivity step for the square detector.
The primitive Poisson identity is the explicit hypothesis of the pairing.
-/

namespace ThreeCubesResearch.Dec27GE.Zagier

open Finset ArithmeticFunction

theorem recover_coeff (ρ α : ℕ → ℤ)
    (h : ∀ k > 0, ρ k = ∑ d ∈ k.divisors, α d) (n : ℕ) (hn : 0 < n) :
    α n = ∑ d ∈ n.divisors, (moebius d : ℤ) * ρ (n/d) := by
  have he := (sum_eq_iff_sum_mul_moebius_eq (f := α) (g := ρ)).mp
    (fun k hk => (h k hk).symm) n hn
  simpa only [Int.cast_id, Nat.sum_divisorsAntidiagonal
    (f := fun i j => (moebius i : ℤ) * ρ j)] using he.symm

def pairedSum (S : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * ∑ x ∈ n.divisorsAntidiagonal, (x.1 : ℝ) * S x.1 x.2

theorem pair_divisors (S : ℕ → ℕ → ℝ) (c : ℝ)
    (h : ∀ a b : ℕ, 0 < a → 0 < b →
       2 * ((a : ℝ)*S a b + (b : ℝ)*S b a) = ((a : ℝ) + b)*c)
    (n : ℕ) :
    (∑ d ∈ n.divisors, (d : ℝ)*c) = pairedSum S n := by
  have balance : ∀ F : ℕ → ℕ → ℝ,
      (∑ d ∈ n.divisors, F d (n/d)) = ∑ d ∈ n.divisors, F (n/d) d := by
    intro F
    exact (Nat.sum_divisorsAntidiagonal (n := n) F).symm.trans
      (Nat.sum_divisorsAntidiagonal' (n := n) F)
  have hp : (∑ d ∈ n.divisors,
      2 * ((d : ℝ)*S d (n/d) + ((n/d : ℕ) : ℝ)*S (n/d) d)) =
      ∑ d ∈ n.divisors, ((d : ℝ) + ((n/d : ℕ) : ℝ))*c := by
    refine sum_congr rfl fun d hd => h d (n/d) (Nat.pos_of_mem_divisors hd) ?_
    obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)
      (Nat.pos_of_mem_divisors hd)
  simp only [← mul_sum, sum_add_distrib, add_mul] at hp
  have h₁ := balance (fun a b => (a : ℝ)*S a b)
  have h₂ := balance (fun a _ => (a : ℝ)*c)
  unfold pairedSum
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (a : ℝ)*S a b)]
  linarith only [hp,h₁,h₂]

theorem paired_inversion (S : ℕ → ℕ → ℝ) (c : ℝ)
    (h : ∀ a b : ℕ, 0 < a → 0 < b →
       2 * ((a : ℝ)*S a b + (b : ℝ)*S b a) = ((a : ℝ) + b)*c)
    (f : ℕ) (hf : 0 < f) :
    (∑ d ∈ f.divisors, (moebius d : ℝ) * pairedSum S (f/d)) = (f : ℝ)*c := by
  have he := (sum_eq_iff_sum_mul_moebius_eq
      (f := fun n : ℕ => (n : ℝ)*c) (g := pairedSum S)).mp
    (fun n _ => pair_divisors S c h n) f hf
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun i j => (moebius i : ℝ) * pairedSum S j)] at he
  exact he

/-- For f(k) = exp(-π(k+1)^4 t²/4), the sum is half the detector kernel. -/
theorem profile_bounds (f : ℕ → ℝ) (hs : Summable f) (ha : StrictAnti f) :
    0 < (∑' k : ℕ, (f k - 2*f (2*k+1))) ∧
    (∑' k : ℕ, (f k - 2*f (2*k+1))) < f 0 := by
  have he : Summable (fun k : ℕ => f (2*k)) :=
    hs.comp_injective (show Function.Injective (fun k : ℕ => 2*k) from by
      intro a b h; dsimp at h; omega)
  have ho : Summable (fun k : ℕ => f (2*k+1)) :=
    hs.comp_injective (show Function.Injective (fun k : ℕ => 2*k+1) from by
      intro a b h; dsimp at h; omega)
  have ht : Summable (fun k : ℕ => f (2*(k+1))) :=
    he.comp_injective (show Function.Injective (fun k : ℕ => k+1) from by
      intro a b h; dsimp at h; omega)
  have hl := Summable.tsum_lt_tsum
    (fun k => (ha (show 2*k < 2*k+1 by omega)).le)
    (ha (show 2*(0 : ℕ) < 2*0+1 by omega)) ho he
  have hu := Summable.tsum_lt_tsum
    (fun k => (ha (show 2*k+1 < 2*(k+1) by omega)).le)
    (ha (show 2*(0 : ℕ)+1 < 2*(0+1) by omega)) ht ho
  have hh := he.tsum_eq_zero_add
  simp only [mul_zero] at hh
  rw [hs.tsum_sub (ho.mul_left 2), ho.tsum_mul_left, ← tsum_even_add_odd he ho]
  constructor <;> linarith only [hl,hu,hh]

#print axioms recover_coeff
#print axioms pair_divisors
#print axioms paired_inversion
#print axioms profile_bounds

end ThreeCubesResearch.Dec27GE.Zagier
