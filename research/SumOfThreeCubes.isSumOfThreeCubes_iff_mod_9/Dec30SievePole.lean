import Dec30SievePartial

/-! The logarithmically weighted prime series retains the full pole of an invertible class. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter Topology
open ArithmeticFunction ArithmeticFunction.vonMangoldt
set_option maxHeartbeats 1200000

variable {C D : ℝ}

variable {q : ℕ} {s : ℝ}

def part (a : ZMod q) (n : ℕ) :=
  if n.Prime then residueClass a n else 0

def other (a : ZMod q) (n : ℕ) := if n.Prime then 0 else residueClass a n

theorem series (a : ZMod q) (h : 1< s) :
    Summable fun n => residueClass a n / (n:ℝ)^s :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt
    ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast h))

theorem prime_series (a : ZMod q) (h : 1< s) :
    Summable fun n => part a n / (n:ℝ)^s := by
  apply Summable.of_nonneg_of_le _ _ (series a h)
  · intro n
    apply div_nonneg _ (by positivity)
    exact ite_nonneg (residueClass_nonneg _ _) le_rfl
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold part
  split
  · exact le_rfl
  exact residueClass_nonneg _ _

theorem class_pole [NeZero q] {a : ZMod q} (u : IsUnit a) :
    ∃ D : ℝ, ∀ s ∈ Set.Ioc (1:ℝ) 2,
      (q.totient:ℝ)⁻¹/(s-1)-D ≤ ∑' n, part a n/(n:ℝ)^s := by
  obtain ⟨C,t⟩ := LSeries_residueClass_lower_bound u
  let H : ℕ → ℝ := fun n => other a n / n
  have b : Summable H := summable_residueClass_non_primes_div a
  refine ⟨C + ∑' n, H n,?_⟩
  intro s h
  have z (n : ℕ) : residueClass a n/(n:ℝ)^s ≤ part a n/(n:ℝ)^s + H n := by
    by_cases i : n.Prime
    · simp [part,H,other,i]
    simp only [part,H,other,i,ite_false,zero_div,zero_add]
    rcases n.eq_zero_or_pos with rfl|j
    · simp
    apply div_le_div_of_nonneg_left (residueClass_nonneg _ _) (by positivity)
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast j) h.1.le
  have l := (t h).trans (Summable.tsum_le_tsum z (series a h.1)
    ((prime_series a h.1).add b))
  rw [(prime_series a h.1).tsum_add b] at l
  linarith only [l]

#print axioms class_pole

end

end ThreeCubesResearch.Sieve
