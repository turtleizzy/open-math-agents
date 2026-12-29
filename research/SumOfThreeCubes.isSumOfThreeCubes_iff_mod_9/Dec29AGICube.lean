import Dec29AGITransfer
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.FieldSimp

/-! Assemble the coefficient conditions over the rational primes. -/
namespace ThreeCubesResearch.AGI

private theorem product_cube (s : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ p ∈ s, p ≠ 3 → 3 ∣ e p) :
    ∃ k y : ℕ, (∏ p ∈ s, p ^ e p) = 3^k * y^3 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,by simp⟩
  | @insert p s hp ih =>
    obtain ⟨k,y,hy⟩ := ih (by
      intro q hq
      exact h q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hp,hy]
    by_cases h3 : p=3
    · subst p
      exact ⟨e 3+k,y,by rw [pow_add,mul_assoc]⟩
    obtain ⟨j,hj⟩ := h p (Finset.mem_insert_self p s) h3
    refine ⟨k,p^j*y,?_⟩
    rw [hj,Nat.mul_comm 3 j,pow_mul,mul_pow]
    ring

theorem integer_cube {n : ℤ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≠ 3 → 3 ∣ padicValInt p n) :
    ∃ k : ℕ, ∃ y : ℤ, n = 3^k * y^3 := by
  let N := n.natAbs
  have fac := Nat.prod_factorization_pow_eq_self (show N ≠ 0 from Int.natAbs_ne_zero.mpr hn)
  rw [Finsupp.prod] at fac
  obtain ⟨k,y,hy⟩ := product_cube N.factorization.support N.factorization (by
    intro p hp hp3
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_def _ hpr]
    exact h p hpr hp3)
  have eq : (n.natAbs:ℤ) = 3^k * (y:ℤ)^3 := by
    exact_mod_cast (fac.symm.trans hy)
  by_cases hpos : 0 ≤ n
  · rw [Int.natAbs_of_nonneg hpos] at eq
    exact ⟨k,y,eq⟩
  rw [← Int.natAbs_neg n, Int.natAbs_of_nonneg (by omega : 0 ≤ -n)] at eq
  exact ⟨k,-(y:ℤ),by linear_combination -eq⟩

theorem rational_cube {q : ℚ} (hq : q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≠ 3 → (3:ℤ) ∣ padicValRat p q) :
    ∃ k : ℕ, ∃ y : ℚ, q = 3^k * y^3 := by
  let N : ℤ := q.num * (q.den:ℤ)^2
  have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hN : (N:ℚ) = q * (q.den:ℚ)^3 := by
    unfold N
    push_cast
    have hu : (q.num:ℚ) = q * q.den := (div_eq_iff hd).mp (Rat.num_div_den q)
    rw [hu]
    ring
  have hn : N ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hN
    exact mul_ne_zero hq (pow_ne_zero 3 hd) hN.symm
  obtain ⟨k,y,hy⟩ := integer_cube hn (by
    intro p hp hp3
    let _ : Fact p.Prime := ⟨hp⟩
    have ht := h p hp hp3
    have hv := congrArg (padicValRat p) hN
    rw [padicValRat.of_int,padicValRat.mul hq (pow_ne_zero 3 hd),padicValRat.pow] at hv
    omega)
  refine ⟨k,(y:ℚ)/q.den,?_⟩
  rw [hy] at hN
  push_cast at hN
  rw [div_pow,← mul_div_assoc]
  exact (eq_div_iff (pow_ne_zero 3 hd)).mpr hN.symm

theorem transfer_class {a b : ℚ} {d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≠ 3 →
        ∃ A : ℚ, A ≠ 0 ∧ padicValRat p (A^3*a^d/b) = 0) :
    ∃ k : ℕ, ∃ y : ℚ, b = a^d * 3^k * y^3 := by
  obtain ⟨k,y,hy⟩ := rational_cube (div_ne_zero hb (pow_ne_zero d ha)) (by
    intro p hp hp3
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨A, hA, hu⟩ := h p hp hp3
    exact leading_unit ha hb hA hu)
  refine ⟨k,y,?_⟩
  rw [(div_eq_iff (pow_ne_zero d ha)).mp hy]
  ring

#print axioms integer_cube
#print axioms rational_cube
#print axioms transfer_class

end ThreeCubesResearch.AGI
