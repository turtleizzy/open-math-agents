import BoundedDensityCubeCancellation
import HarmonicFailurePatterns

/-! If a target fails, even its bounded witnessed failures on one fixed
irreducible chart admit arbitrarily many disjoint pairs of the same sum.
Excluding just one four-prime additive configuration above some threshold
is therefore equivalent to integral solubility. -/
noncomputable section
namespace ThreeCubesResearch.CancellationFailurePatterns
open Finset Filter SumOfThreeCubes PrimeDenominatorForms DegreeOnePrimeEuler
  BoundedDensityCubeCancellation HarmonicFailurePatterns
open scoped Classical Topology

theorem obstruction (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) :
    ∃ a b c d : ℤ, a≠0 ∧ IsCoprime a d ∧ Irreducible (polynomial a b c d) ∧
    ∃ B : ℕ, 0<B ∧ ∀ (M k : ℕ), 0<M → 0<k → ∀ color : ℕ → Fin M, ∀ L : ℕ,
      ∃j : ℕ, L≤j ∧ Nonempty (Pairs (fun p => HasRoot a b c d p ∧ BoundedFailure n p)
        M color j (128*k*(B*M)^2*(j+1)^2) k) := by
  obtain ⟨a,b,c,d,ha,cop,irr,δ,hδ,mass⟩ := BoundedDensityCubeCancellation.obstruction n adm unrep
  exact ⟨a,b,c,d,ha,cop,irr,symmetric_windows hδ mass⟩

def NoRepeatedSum (n : ℤ) : Prop :=
  ∃ L : ℕ, ∀ t u : Finset ℕ, t.card=2 → u.card=2 → Disjoint t u →
    (∀p∈t∪u,L<p ∧ BoundedFailure n p) → (∑p∈t,p)≠∑p∈u,p

theorem integrality_iff (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    IsSumOfThreeCubes n ↔ NoRepeatedSum n := by
  constructor
  · intro rep
    refine ⟨0,?_⟩
    intro t u card _ _ all _
    obtain ⟨p,pt⟩ := card_pos.mp (by omega : 0<t.card)
    obtain ⟨_,_,_,q,_,_,_,_,_,_,_,_,bad⟩ := (all p (mem_union_left _ pt)).2
    obtain ⟨x,y,z,h⟩ := rep
    exact bad ⟨q*x,q*y,q*z,by rw [h];ring⟩
  · rintro ⟨L,exclude⟩
    by_contra unrep
    obtain ⟨a,b,c,d,_,_,_,B,_,windows⟩ := obstruction n adm unrep
    obtain ⟨j,large,⟨pat⟩⟩ := windows 1 2 (by decide) (by decide) (fun _ => 0) L
    obtain ⟨t,ht,u,hu,ne⟩ := Finset.one_lt_card.mp (show 1<pat.pairs.card from pat.count)
    obtain ⟨tc,ts,tm⟩ := pat.data t ht
    obtain ⟨uc,us,um⟩ := pat.data u hu
    apply exclude t u tc uc (pat.separate t ht u hu ne) _ (ts.trans us.symm)
    intro p hp
    have less : L<2^j := large.trans_lt Nat.lt_two_pow_self
    rcases mem_union.mp hp with h|h
    · exact ⟨less.trans (tm p h).1,(tm p h).2.2.2.1.2⟩
    · exact ⟨less.trans (um p h).1,(um p h).2.2.2.1.2⟩

#print axioms obstruction
#print axioms integrality_iff
end ThreeCubesResearch.CancellationFailurePatterns
