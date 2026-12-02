import DegreeOneCubicBins

/-! For any rational interval of exponents with positive width, the root
primes of an irreducible cubic have a uniformly positive reciprocal mass in
arbitrarily large intervals of the form (t^m,t^n]. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler
open Finset Filter PrimeDenominatorForms
open scoped Classical Topology

theorem rich_intervals (a b c d : ℤ) (irr : Irreducible (polynomial a b c d))
    {m n : ℕ} (hm : 0 < m) (mn : m < n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ L : ℕ, ∃ t : ℕ, L≤t ∧
      c₀ ≤ rootSum a b c d (t^n)-rootSum a b c d (t^m) := by
  classical
  obtain ⟨A,D,hA,lower⟩ := cumulated_bins a b c d irr hm mn
  have logpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  let h := (Real.log 2)/(2*A*m)
  have hpos : 0<h := by dsimp [h]; positivity
  refine ⟨h,hpos,?_⟩
  intro L
  by_contra! none
  let mass (j : ℕ) := ∑ i ∈ range m, binMass (rootSum a b c d) m n j i
  have late (j : ℕ) (hj : L≤j) : mass j ≤ m*h := by
    calc
      _ ≤ ∑ _i ∈ range m, h := by
        apply sum_le_sum
        intro i _
        apply (none _ ?_).le
        have p := (Nat.lt_pow_self (by decide : 1<2) (n:=j)).le
        have ex : 2^j ≤ (m+i)*2^j := Nat.le_mul_of_pos_left _ (by omega)
        exact hj.trans (p.trans (ex.trans (Nat.lt_pow_self (by decide : 1<2) (n:=(m+i)*2^j)).le))
      _ = _ := by simp
  let firstSum := ∑ j ∈ range L, mass j
  have upper (k : ℕ) : ∑ j ∈ range (L+k), mass j ≤ firstSum + k*(m*h) := by
    induction k with
    | zero => simp [firstSum]
    | succ k ih =>
      rw [←Nat.add_assoc, sum_range_succ, Nat.cast_succ]
      linarith [late (L+k) (by omega)]
  obtain ⟨J₀,low⟩ := eventually_atTop.mp lower
  obtain ⟨K,hK⟩ := exists_nat_gt ((2*(A*firstSum+D))/(Real.log 2))
  let k := max K J₀
  have hk : 2*(A*firstSum+D)<k*Real.log 2 := by
    have hlt := (div_lt_iff₀ logpos).mp hK
    have hle : (K:ℝ) ≤ k := by exact_mod_cast Nat.le_max_left K J₀
    exact hlt.trans_le (mul_le_mul_of_nonneg_right hle logpos.le)
  have lo := low (L+k) ((Nat.le_max_right K J₀).trans (Nat.le_add_left ..))
  change ((L+k:ℕ):ℝ)*Real.log 2 ≤ A*(∑ j ∈ range (L+k), mass j)+D at lo
  rw [Nat.cast_add] at lo
  have up := mul_le_mul_of_nonneg_left (upper k) hA.le
  have heq : A*(m*h) = Real.log 2/2 := by
    dsimp [h]
    field_simp
  have Lpos : 0 ≤ (L:ℝ)*Real.log 2 := by positivity
  rw [mul_add, show A*(k*(m*h)) = k*(A*(m*h)) by ring,heq] at up
  linarith

#print axioms rich_intervals
end ThreeCubesResearch.DegreeOnePrimeEuler
