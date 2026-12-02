import HBMTranslatedRegularIdeals
import Mathlib.Data.ZMod.QuotientRing

/-! Multiplicity of squarefree cubic root labels, used in the large-gcd
part of the primitive-coordinate sum. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedRootMultiplicity
open Finset HBMTranslatedLocalDensity HBMTranslatedIdealLines HBMTranslatedNormIdeal PrimeDenominatorForms

def poly {q : ℕ} (a b c d : ℤ) (t : ZMod q) : ZMod q :=
  (a:ZMod q)*t^3+(b:ZMod q)*t^2+(c:ZMod q)*t+(d:ZMod q)

private noncomputable def crt {q : ℕ} (sq : Squarefree q) :
    ZMod q ≃+* ((p : q.primeFactors) → ZMod p.val) := by
  have prod : (∏ i : q.primeFactors,(i:ℕ))=q := by
    exact (Finset.prod_coe_sort q.primeFactors (fun n : ℕ => n)).trans (Nat.prod_primeFactors_of_squarefree sq)
  apply (ZMod.ringEquivCongr prod.symm).trans
  apply ZMod.prodEquivPi (fun i : q.primeFactors => (i:ℕ))
  rintro i j ne
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.2)
    (Nat.prime_of_mem_primeFactors j.2)).2 (fun e => ne (Subtype.ext e))

theorem squared_tau (q : ℕ) (sq : Squarefree q) :
    3^q.primeFactors.card≤q.divisors.card^2 := by
  have eq : q.divisors.card=2^q.primeFactors.card := by
    rw [Nat.card_divisors sq.ne_zero]
    calc
      _ = ∏ _p ∈ q.primeFactors,2 := by
        apply prod_congr rfl
        intro p hp
        rw [Nat.factorization_eq_one_of_squarefree sq (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
      _ = _ := by simp
  rw [eq,←pow_mul,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

/-- There are at most 3^ω(q), hence at most τ(q)², affine cubic roots at
a squarefree modulus q where the leading coefficient is a unit. -/
theorem root_count {q : ℕ} (sq : Squarefree q) (a b c d : ℤ) (ha : IsUnit (a:ZMod q)) :
    Nat.card {t : ZMod q // poly a b c d t=0}≤q.divisors.card^2 := by
  classical
  let : NeZero q := ⟨sq.ne_zero⟩
  let E := crt sq
  let (p : q.primeFactors) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let R (p : q.primeFactors) : ZMod q →+* ZMod p.val :=
    (Pi.evalRingHom (fun z : q.primeFactors => ZMod z.val) p).comp E.toRingHom
  let send (t : {t : ZMod q // poly a b c d t=0}) (p : q.primeFactors) :
      Roots (a:ZMod p.val) b c d := ⟨R p t.1,by
    have h := congrArg (R p) t.2
    simpa [poly,HBMTranslatedLocalDensity.form] using h⟩
  have inject : Function.Injective send := by
    intro x y eq
    apply Subtype.ext
    apply E.injective
    funext p
    exact congrArg Subtype.val (congrFun eq p)
  rw [Nat.card_eq_fintype_card]
  apply (Fintype.card_le_of_injective send inject).trans
  rw [Fintype.card_pi]
  apply le_trans _ (squared_tau q sq)
  calc
    _ ≤ ∏ _p : q.primeFactors,3 := by
      apply prod_le_prod'
      intro p _
      apply at_most_three
      have h := ha.map (R p)
      simpa using h.ne_zero
    _ = _ := by simp
#print axioms root_count
end ThreeCubesResearch.HBMTranslatedRootMultiplicity
