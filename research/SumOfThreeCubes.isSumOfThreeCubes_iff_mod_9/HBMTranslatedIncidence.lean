import HBMTranslatedShortLines
import Mathlib.Data.Nat.Factorization.Basic

/-! Prime-root multiplicities of the dual frequencies in §2 of the
translated cubic sieve. -/
namespace ThreeCubesResearch.HBMTranslatedIncidence
open Finset HBMTranslatedShortLines PrimeDenominatorForms

/-- A nonzero integer below Q^k has fewer than k distinct prime divisors at least Q. -/
theorem dyadic_divisors (primes : Finset ℕ) {n Q k : ℕ} (hn : 0<n) (hQ : 1<Q)
    (good : ∀ p ∈ primes,p.Prime ∧ p∣n ∧ Q≤p) (bound : n<Q^k) : primes.card<k := by
  have sub : primes⊆n.primeFactors := by
    intro p hp
    obtain ⟨prime,div,_⟩ := good p hp
    exact Nat.mem_primeFactors.2 ⟨prime,div,hn.ne'⟩
  have prod_dvd : (∏ p ∈ primes,p)∣n := (prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd n)
  have e : Q^primes.card ≤ ∏ p ∈ primes,p := by
    simpa using (prod_le_prod' (s:=primes) (f:=fun _ => Q) (g:=id) (fun p hp => (good p hp).2.2))
  exact Nat.lt_of_not_ge (fun hk => bound.not_ge ((Nat.pow_le_pow_right hQ.le hk).trans (e.trans (Nat.le_of_dvd hn prod_dvd))))

/-- At most three dyadic prime-root frequency labels can contain a given
nonzero vector of sup norm at most Q when Q exceeds the coefficient size. -/
theorem three_labels {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (lines : Finset (ℕ×ℕ)) {v : ℤ×ℤ} {Q : ℕ} (hq : 1<Q) (coef : coeffSize a b c d<Q)
    (vh : height v≤Q) (good : ∀ i ∈ lines,Witness a b c d i v) (lower : ∀ i ∈ lines, Q ≤ i.1) :
    lines.card≤3 := by
  classical
  by_cases empty : lines=∅
  · simp [empty]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.2 empty
  have y : v.2≠0 := by intro e; exact (good i hi).y_ne (by rw [e,Int.cast_zero])
  let N := (form a b c d v.1 v.2).natAbs
  have hp : 0<N := Int.natAbs_pos.2 (nonzero_value ha irr y)
  have bound : N<Q^4 := by
    calc
      _ ≤ coeffSize a b c d*height v^3 := value_bound _ _ _ _ _
      _ ≤ coeffSize a b c d*Q^3 := by gcongr
      _ < Q*Q^3 := Nat.mul_lt_mul_of_pos_right coef (by positivity)
      _ = Q^4 := by ring
  have inj : Set.InjOn Prod.fst (lines:Set (ℕ×ℕ)) := by
    rintro ⟨p,r⟩ hl ⟨q,s⟩ hr eq
    change p=q at eq
    subst q
    have l := good (p,r) hl
    have h := good (p,s) hr
    let : Fact p.Prime := ⟨l.prime⟩
    have e : (r:ZMod p)*(v.2:ZMod p)=(s:ZMod p)*(v.2:ZMod p) := l.onLine.symm.trans h.onLine
    have ee := congrArg ZMod.val (mul_right_cancel₀ l.y_ne e)
    rw [ZMod.val_natCast_of_lt l.root_lt,ZMod.val_natCast_of_lt h.root_lt] at ee
    exact Prod.ext rfl ee
  have small := dyadic_divisors (lines.image Prod.fst) hp hq (by
    intro p here
    obtain ⟨l,hl,rfl⟩ := mem_image.1 here
    exact ⟨(good l hl).prime,prime_dvd (good l hl),lower l hl⟩) bound
  rw [card_image_of_injOn inj] at small
  omega

#print axioms three_labels
end ThreeCubesResearch.HBMTranslatedIncidence
