import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divisibility and local-exponent arithmetic for a single cyclic family. -/
namespace ThreeCubesResearch.Dec26Endpoint63Indices

def den (i j m : ℕ) := 2^i*3^j*m

def idx (L : ℕ → ℕ) (i j m : ℕ) :=
  if j = 0 then m else den (i+1) (j-1) m * L i

theorem index_dvd (L : ℕ → ℕ) (hL : ∀ a b, a ≤ b → L a ∣ L b)
    {i j m i' j' m' : ℕ} (hi : i ≤ i') (hj : j ≤ j') (hm : m ∣ m') :
    den i j m ∣ den i' j' m' ∧ idx L i j m ∣ idx L i' j' m' := by
  have hd : ∀ a b c d, a ≤ b → c ≤ d → den a c m ∣ den b d m' :=
    fun a b c d hab hcd =>
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 2 hab) (pow_dvd_pow 3 hcd)) hm
  refine ⟨hd _ _ _ _ hi hj,?_⟩
  by_cases hj' : j'=0
  · simpa [idx, hj', show j=0 by omega] using hm
  by_cases hj0 : j=0
  · simp only [idx,hj0,if_true,if_neg hj']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm _) _
  simp only [idx,if_neg hj0,if_neg hj']
  exact Nat.mul_dvd_mul (hd _ _ _ _ (by omega) (by omega)) (hL _ _ hi)

private theorem ord_den {m : ℕ} (hm : m≠0) (i j q : ℕ) :
    (den i j m).factorization q =
      (if 2=q then i else 0) + (if 3=q then j else 0) + m.factorization q := by
  unfold den
  rw [Nat.factorization_mul (by positivity) hm, Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply]
  split_ifs <;> simp

theorem exact_index {R i j m D : ℕ} (L : ℕ → ℕ)
    (hm : m≠0) (hmR : m ∣ R) (hm2 : ¬ 2∣m) (hm3 : ¬ 3∣m)
    (hj : j=0 → i=0) (hL : L i ≠ 0)
    (hcop : ∀ q : ℕ, q.Prime → (q=2 ∨ q=3 ∨ q∣R) → ¬q∣L i)
    (hD : D ≠ 0)
    (h2 : D.factorization 2 = (idx L i j m).factorization 2 - 1)
    (h3 : D.factorization 3 =
      if 2∣idx L i j m then (idx L i j m).factorization 3 + 1 else 0)
    (hq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
      D.factorization q = if q∣R then (idx L i j m).factorization q else 0) :
    D = den i j m := by
  have m2 := Nat.factorization_eq_zero_of_not_dvd hm2
  have m3 := Nat.factorization_eq_zero_of_not_dvd hm3
  have ix : ∀ q : ℕ, q.Prime → (q=2 ∨ q=3 ∨ q∣R) →
      (idx L i j m).factorization q =
      if j=0 then m.factorization q else
        (if 2=q then i+1 else 0)+(if 3=q then j-1 else 0)+m.factorization q := by
    intro q qp qs
    unfold idx
    by_cases hj0 : j=0
    · simp only [if_pos hj0]
    · rw [if_neg hj0, if_neg hj0,
        Nat.factorization_mul (by unfold den; positivity) hL, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (hcop q qp qs), add_zero, ord_den hm]
  apply Nat.eq_of_factorization_eq hD (by unfold den; positivity)
  intro q
  rw [ord_den hm]
  by_cases hq2 : q=2
  · subst q
    rw [h2,ix 2 Nat.prime_two (by simp)]
    by_cases hj0 : j=0
    · simp [hj0,hj hj0,m2]
    · simp [hj0,m2]
  by_cases hq3 : q=3
  · subst q
    rw [h3,ix 3 Nat.prime_three (by simp)]
    by_cases hj0 : j=0
    · simp [hj0,idx,hm2,m3]
    · have h2i : 2 ∣ idx L i j m := by
        rw [idx,if_neg hj0]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_pow (dvd_refl 2) (Nat.succ_ne_zero i)) _) _) _
      simp only [if_pos h2i, if_neg hj0,m3]
      simp
      omega
  have n2 : ¬ 2=q := Ne.symm hq2
  have n3 : ¬ 3=q := Ne.symm hq3
  simp only [if_neg n2,if_neg n3,zero_add]
  by_cases qp : q.Prime
  · rw [hq q qp hq2 hq3]
    by_cases qR : q∣R
    · rw [if_pos qR,ix q qp (by simp [qR])]
      simp [n2,n3]
    · rw [if_neg qR,Nat.factorization_eq_zero_of_not_dvd
        (show ¬q∣m from fun h => qR (dvd_trans h hmR))]
  · rw [Nat.factorization_eq_zero_of_not_prime _ qp, Nat.factorization_eq_zero_of_not_prime _ qp]

/-- On a 3-integral pair at a hard level the tangent numerators have exactly
one ternary factor, while the difference of the two cubes is zero modulo nine. -/
theorem tangent_at_three : ∀ x y : ZMod 9,
    (x^3+y^3=2 ∨ x^3+y^3= -2) →
      x^3-y^3=0 ∧ x*(x^3+2*y^3) ≠ 0 ∧ y*(2*x^3+y^3) ≠ 0 := by
  decide +kernel

end ThreeCubesResearch.Dec26Endpoint63Indices

#print axioms ThreeCubesResearch.Dec26Endpoint63Indices.index_dvd
#print axioms ThreeCubesResearch.Dec26Endpoint63Indices.exact_index
#print axioms ThreeCubesResearch.Dec26Endpoint63Indices.tangent_at_three
