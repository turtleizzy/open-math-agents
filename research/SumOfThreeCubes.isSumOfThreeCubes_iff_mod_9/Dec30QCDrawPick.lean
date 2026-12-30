import Dec30QCDrawPack

/-! All combinations of allowable prime-field slopes extend past the exceptional primes. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {m : ℤ} {A : Anchor m}

namespace Pack

variable (K : Pack A)

def Choices (p : K.P) : Finset (ZMod p.val × ZMod p.val) := slopes m A.c

theorem many (p : K.P) : p.val^2 ≤ 24*(K.Choices p).card :=
  many_slopes (K.size p).1 (K.size p).2.1 (K.size p).2.2.1

instance nonempty (p : K.P) : Nonempty (K.Choices p) := by
  have e := K.many p
  have h := pow_pos (K.prime p).pos 2
  obtain ⟨x,t⟩ := card_pos.mp (by omega : 0 < (K.Choices p).card)
  exact ⟨⟨x,t⟩⟩

abbrev Base := ∀ p : K.P, K.Choices p

theorem regular (x : K.Base) {a b : ℤ}
    (ha : ∀ p : K.P, (a:ZMod p.val)=(x p).val.1)
    (hb : ∀ p : K.P, (b:ZMod p.val)=(x p).val.2) :
    Clean m A.c K.G a b := by
  choose u v w e using fun p => get_slope (x p).property
  obtain ⟨r,hr⟩ := K.crt u
  obtain ⟨s,hs⟩ := K.crt v
  obtain ⟨t,ht⟩ := K.crt w
  refine ⟨r,s,t,K.paste ?_,K.prime_to ?_,K.prime_to ?_,K.paste ?_,K.paste ?_⟩
  · intro p
    push_cast
    rw [hr,hs,ht]
    exact (e p).2.2.1.symm
  · intro p
    push_cast
    rw [hr]
    exact mul_ne_zero (mul_ne_zero (K.size p).2.2.2
      (pow_ne_zero _ (K.size p).2.2.1)) (e p).1
  · intro p
    push_cast
    rw [hs]
    exact mul_ne_zero (mul_ne_zero (K.size p).2.2.2
      (pow_ne_zero _ (K.size p).2.2.1)) (e p).2.1
  · intro p
    push_cast
    rw [hr,ha,ht]
    exact (e p).2.2.2.1
  · intro p
    push_cast
    rw [hs,hb,ht]
    exact (e p).2.2.2.2

structure Plan where
  a : K.Base → ℤ
  b : K.Base → ℤ
  fits : ∀ x, Fits A K.G (a x) (b x)
  read : ∀ x (p : K.P), ((a x : ZMod p.val),(b x : ZMod p.val))=(x p).val

theorem plan : Nonempty K.Plan := by
  choose a ea fa using fun x : K.Base => K.with_bad (A.x^2) (fun p => (x p).val.1)
  choose b eb fb using fun x : K.Base => K.with_bad (A.y^2) (fun p => (x p).val.2)
  exact ⟨⟨a,b, fun x => ⟨K.cp,ea x,eb x,K.regular x (fa x) (fb x)⟩,
    fun x p => Prod.ext (fa x p) (fb x p)⟩⟩

#print axioms plan
#print axioms many

end Pack

end Draw

end ThreeCubesResearch.QC
