import Dec30QCDnsGood

/-! One rational slope works at all moduli including prime powers at the target. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

def Local (i j h n : ℤ) := ∀ M : ℕ, M ≠ 0 → Represents (poly i j h) n M

theorem Chosen.powers (q : Chosen n i j) (d : j ∣ i*h+3) (hp : p.Prime) (e : ℕ) :
    Represents (poly i j h) n (p^e) := by
  by_cases b : (p:ℤ) ∣ 630*n
  · exact q.bad hp b h e
  have r := eleven hp b
  have pn : ¬ (p:ℤ) ∣ n := fun u => b (dvd_mul_of_dvd_right u _)
  have co := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr pn
  apply lift p e hp co
  rw [if_neg (by omega : p ≠ 3)]
  let : Fact p.Prime := ⟨hp⟩
  have a : (n:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pn
  by_cases x : (j:ZMod p)=0
  · exact q.den_prime d x
  by_cases y : (i:ZMod p)=0
  · exact q.num_prime a y x h
  exact field (regular r a y x h)

theorem Chosen.all (q : Chosen n i j) (d : j ∣ i*h+3) : Local i j h n := by
  intro M hm
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,0,one_dvd _⟩
  | prime_pow p e hp _ => exact q.powers d hp e
  | coprime a b ha hb hab ihA ihB =>
    exact combine hab (ihA (by omega)) (ihB (by omega))

theorem Local.negate (q : Local i j h (-n)) : Local i j h n := by
  intro M hM
  obtain ⟨s,t,r,e⟩ := q M hM
  refine ⟨-s,-t,-r,?_⟩
  unfold value form at e ⊢
  linear_combination -e

#print axioms Chosen.powers
#print axioms Chosen.all
#print axioms Local.negate

end Dns

end ThreeCubesResearch.QC
