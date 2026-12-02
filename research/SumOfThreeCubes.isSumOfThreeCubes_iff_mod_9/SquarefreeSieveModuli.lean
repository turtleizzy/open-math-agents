import SquarefreeCubicDensities
import Mathlib.Data.Nat.GCD.BigOperators

/-! Distinct prime supports index distinct squarefree moduli. Root counts multiply,
and the elementary subpower bound controls the grid remainder. -/
namespace ThreeCubesResearch.SquarefreeCubicDensities
open Finset

def rho (a b c d : ℤ) (q : ℕ) : ℕ :=
  if h:q=0 then 0 else haveI : NeZero q := ⟨h⟩; (roots q a b c d).card

@[simp] theorem rho_pos_mod (a b c d : ℤ) (q : ℕ) [NeZero q] :
    rho a b c d q=(roots q a b c d).card := dif_neg (NeZero.ne _)

theorem rho_one (a b c d : ℤ) : rho a b c d 1=1 := by
  rw [rho_pos_mod,roots]
  simp [Subsingleton.elim (α:=ZMod 1) (value a b c d _ _) 0]

private theorem cop_modulus {p : ℕ} {S : Finset ℕ} (hp : p.Prime) (h : p∉S) (prime : ∀q∈S,q.Prime) :
    p.Coprime (∏q∈S,q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp (prime q hq)).mpr (fun eq => h (eq ▸ hq)))

theorem rho_modulus (a b c d : ℤ) (S : Finset ℕ) (prime : ∀p∈S,p.Prime) :
    rho a b c d (∏p∈S,p)=∏p∈S,rho a b c d p := by
  induction S using Finset.induction_on with
  | empty => simpa using rho_one a b c d
  | @insert p S hp ih =>
    have pr : ∀q∈S,q.Prime := fun q hq => prime q (mem_insert_of_mem hq)
    have pp := prime p (mem_insert_self _ _)
    have : NeZero p := ⟨pp.ne_zero⟩
    have : NeZero (∏q∈S,q) := ⟨prod_ne_zero_iff.mpr (fun q hq => (pr q hq).ne_zero)⟩
    rw [prod_insert hp,prod_insert hp,←ih pr,rho_pos_mod,rho_pos_mod,rho_pos_mod,
      multiplicative a b c d (cop_modulus pp hp pr)]

theorem modulus_dvd (S : Finset ℕ) (prime : ∀p∈S,p.Prime) (m : ℤ) :
    ((∏p∈S,p:ℕ):ℤ)∣m ↔ ∀p∈S,(p:ℤ)∣m := by
  simp only [Int.natCast_dvd]
  constructor
  · intro dv p hp;exact (dvd_prod_of_mem id hp).trans dv
  · intro allp
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
        have pr : ∀q∈S,q.Prime := fun q hq => prime q (mem_insert_of_mem hq)
        rw [prod_insert hp]
        exact (cop_modulus (prime p (mem_insert_self _ _)) hp pr).mul_dvd_of_dvd_of_dvd
          (allp p (mem_insert_self _ _)) (ih pr (fun q hq => allp q (mem_insert_of_mem hq)))

theorem modulus_injective {S T : Finset ℕ} (hs : ∀p∈S,p.Prime) (ht : ∀p∈T,p.Prime)
    (eq : (∏p∈S,p)=(∏p∈T,p)) : S=T := by
  rw [← Nat.primeFactors_prod hs,eq,Nat.primeFactors_prod ht]

/-- Fixed elementary constant, for every positive integer exponent denominator `e`. -/
theorem subpower (e : ℕ) (S : Finset ℕ) (positive : ∀p∈S,0<p) :
    (3^S.card)^e ≤ (3^e)^(3^e)*(∏p∈S,p) := by
  let L : ℕ := 3^e
  have Lpos : 0<L := by dsimp [L];positivity
  have bound (p : ℕ) (hp:p∈S) : L ≤ (if p<L then L else 1)*p := by
    split
    · simpa using Nat.mul_le_mul_left L (positive p hp)
    · rename_i h;simpa using (le_of_not_gt h)
  have H := prod_le_prod' bound
  change (3^S.card)^e ≤ L^L*(∏p∈S,p)
  rw [←pow_mul,Nat.mul_comm, pow_mul]
  change L^S.card≤_
  simp only [prod_const,prod_mul_distrib,prod_ite,one_pow,mul_one] at H
  have card : (S.filter (·<L)).card≤L := by
    simpa using card_le_card (show S.filter (·<L)⊆range L from fun p h => mem_range.mpr (mem_filter.mp h).2)
  exact H.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Lpos card))

theorem rho_growth (a b c d : ℤ) (S : Finset ℕ) (prime : ∀p∈S,p.Prime) (cop : IsCoprime a d) :
    rho a b c d (∏p∈S,p)≤3^S.card*(∏p∈S,p) := by
  rw [rho_modulus _ _ _ _ _ prime]
  have H := prod_le_prod' (s:=S) (fun p hp => show rho a b c d p≤3*p from by
    have : Fact p.Prime := ⟨prime p hp⟩
    rw [rho_pos_mod]
    exact (local_bound a b c d p cop).1)
  change (∏p∈S,rho a b c d p)≤∏p∈S,(fun _ : ℕ => 3) p * id p at H
  rw [prod_mul_distrib,prod_const] at H;exact H

#print axioms rho_modulus
#print axioms modulus_dvd
#print axioms subpower
#print axioms rho_growth
end ThreeCubesResearch.SquarefreeCubicDensities
