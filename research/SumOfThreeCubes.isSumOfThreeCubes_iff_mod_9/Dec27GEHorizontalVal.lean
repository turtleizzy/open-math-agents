import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum

/-! The three nontrivial cubic radicals in the horizontal surfaces. -/
namespace ThreeCubesResearch.Dec27GE.Horizontal

variable {p : ℕ} [Fact p.Prime]

theorem third_radical (n s k : ℚ) (hp : p≠2) (hn : n≠0)
    (hv : padicValRat p n % 3 ≠ 0) : k^3 ≠ n*(2*n-s^3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : padicValRat p 2 = 0 := by
    have h := padicValRat.of_nat (p := p) (n := 2)
    rw [padicValNat_primes hp] at h
    norm_num at h
    exact h
  have hn2 : 2*n ≠ 0 := mul_ne_zero (by norm_num) hn
  have h2n : padicValRat p (2*n)=padicValRat p n := by
    rw [padicValRat.mul (by norm_num) hn,h2,zero_add]
  have hn3 : 2*n-s^3 ≠ 0 := by
    intro h
    have e := congrArg (padicValRat p) (sub_eq_zero.mp h)
    rw [h2n,padicValRat.pow] at e
    norm_num at e
    omega
  intro h
  have e := congrArg (padicValRat p) h
  rw [padicValRat.mul hn hn3,padicValRat.pow] at e
  by_cases hs : s=0
  · rw [hs,zero_pow (by decide : 3≠0),sub_zero,h2n] at e
    norm_num at e
    omega
  rw [sub_eq_add_neg] at hn3 e
  have hdiff : padicValRat p (2*n) ≠ padicValRat p (-(s^3)) := by
    rw [h2n,padicValRat.neg,padicValRat.pow]
    norm_num
    omega
  rw [padicValRat.add_eq_min hn3 hn2 (neg_ne_zero.mpr (pow_ne_zero 3 hs)) hdiff,
    h2n,padicValRat.neg,padicValRat.pow] at e
  norm_num at e
  omega

theorem third_radical_int (n s k : ℤ) (hp : p≠2) (hn : n≠0)
    (hv : padicValNat p n.natAbs % 3 ≠ 0) : k^3 ≠ n*(2*n-s^3) := by
  have hv' : padicValRat p (n:ℚ) % 3 ≠ 0 := by
    rw [padicValRat.of_int]
    change (padicValNat p n.natAbs : ℤ) % 3 ≠ 0
    omega
  exact_mod_cast third_radical (p := p) n s k hp (by exact_mod_cast hn) hv'

end ThreeCubesResearch.Dec27GE.Horizontal

#print axioms ThreeCubesResearch.Dec27GE.Horizontal.third_radical
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.third_radical_int
