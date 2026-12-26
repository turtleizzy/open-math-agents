import Dec26Shared

/-! The complete finite congruence. The definition of the test uses
only integer operations, the factorization of the absolute value of
the level, and arithmetic in the integral basis of ℤ[ω]. -/
namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual QuadraticAlgebra CubicPower TripleReciprocity

def sumAt (m : ℕ) (C : Eis) (j : ℕ) : ℤ :=
  ∑ q ∈ m.primeFactors, (m.factorization q:ℤ) * corrected q C j

def test (n a b : ℤ) : ℤ :=
  let x := a/(a.gcd b:ℤ)
  let y := b/(a.gcd b:ℤ)
  sumAt n.natAbs (chart x y) (shift x y)

variable {m : ℕ} {x y a b r z t n : ℤ}

lemma add_images {S : Finset ℕ} {w : ℕ → ℤ} {u : ℕ → Eis}
    (h : ∀ q∈S, (u q)^3=1 ∧ (u q).im ≡ w q [ZMOD 3]) :
    (∏ q∈S, u q)^3=1 ∧ (∏ q∈S, u q).im ≡ ∑ q∈S, w q [ZMOD 3] := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    obtain ⟨hq1,hq2⟩ := h q (Finset.mem_insert_self _ _)
    obtain ⟨hs1,hs2⟩ := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert hq,Finset.sum_insert hq]
    exact ⟨by rw [mul_pow,hq1,hs1,one_mul],(RamifiedSymbol.im_prod hq1 hs1).trans (hq2.add hs2)⟩

theorem pair_test (hm : m≠0) (co : IsCoprime x y) (hr : r≠0) (ht : t≠0)
    (eq : r^3*(x^3+y^3)+z^3=(m:ℤ)*t^3) :
    3∣sumAt m (chart x y) (shift x y) := by
  let S := m.primeFactors ∪ (N (chart x y)).primeFactors
  let w := fun q => (m.factorization q:ℤ)*corrected q (chart x y) (shift x y)
  obtain ⟨u,hu,he⟩ := complete_law hm (chart_properties co).1
  have h : ∀ q∈S, (u q)^3=1 ∧ (u q).im ≡ w q [ZMOD 3] := by
    intro q hq
    have hp : Nat.Prime q := by
      rcases Finset.mem_union.mp hq with h|h <;> exact Nat.prime_of_mem_primeFactors h
    exact ⟨(hu q hq).1,rule_digit hp hm co hr ht eq (hu q hq)⟩
  have hc := (add_images h).2
  have hs : sumAt m (chart x y) (shift x y)=∑ q∈S, w q := by
    apply Finset.sum_subset (show m.primeFactors ⊆ S from Finset.subset_union_left)
    intro q _ hq
    have zq : m.factorization q=0 := Finsupp.notMem_support_iff.mp (by
      rw [Nat.support_factorization];exact hq)
    simp only [zq,Nat.cast_zero,zero_mul]
  rw [hs]
  rw [show ∏ q∈S, u q=1 from he,im_one] at hc
  simpa using Int.modEq_iff_dvd.mp hc

lemma empty_test (n : ℤ) : test n 0 0=0 := by
  have hz : N (chart 0 0) = 0 := by decide +kernel
  have hs : shift 0 0 = 0 := by decide +kernel
  simp [test,sumAt,corrected,hz,hs]

/-- No restriction on n, its prime multiplicities, signs, common factors,
or divisibility of the denominator. Even a+b=0 is permitted. -/
theorem all_levels (ht : t≠0) (eq : a^3+b^3+z^3=n*t^3) :
    3∣test n a b := by
  by_cases hn : n=0
  · simp [hn,test,sumAt]
  by_cases hg : a.gcd b=0
  · obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp hg
    rw [ha,hb,empty_test]
    exact dvd_zero _
  have m0 := Int.natAbs_ne_zero.mpr hn
  let x := a/(a.gcd b:ℤ)
  let y := b/(a.gcd b:ℤ)
  have co : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr
    (Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero hg))
  have ex : x*(a.gcd b:ℤ)=a := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have ey : y*(a.gcd b:ℤ)=b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h : (a.gcd b:ℤ)^3*(x^3+y^3)+z^3=n*t^3 := by
    rw [mul_add,mul_comm _ (x^3),mul_comm _ (y^3),←mul_pow,←mul_pow,ex,ey,eq]
  have r0 : (a.gcd b:ℤ)≠0 := by exact_mod_cast hg
  rcases Int.natAbs_eq n with he|he
  · exact pair_test m0 co r0 ht (z:=z) (by rw [h,←he])
  · exact pair_test m0 co r0 (neg_ne_zero.mpr ht) (z:=z) (by rw [h];linear_combination t^3*he)

theorem integral (eq : a^3+b^3+z^3=n) : 3∣test n a b :=
  all_levels (t:=1) one_ne_zero (z:=z) (by simpa using eq)

#print axioms all_levels
#print axioms integral
end ThreeCubesResearch.AdjustedCubic
