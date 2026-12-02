import CommonCubeTwistPatterns
import PrimeTwistRational

/-! A four-point criterion on one common cubic surface. -/
noncomputable section
namespace ThreeCubesResearch.CommonTwistExactCriterion
open Finset SumOfThreeCubes PrimeTwistRational GreedyCubeTwists
open scoped Classical

def Four (n : ℤ) (L : ℕ) : Prop :=
  ∃q : ℕ,0<q ∧ Squarefree q ∧ (∀l : ℕ,l.Prime → l∣q → L<l) ∧
    ¬IsSumOfThreeCubes ((q:ℤ)^3*n) ∧ ∃t u : Finset ℕ,
      t.card=2 ∧ u.card=2 ∧ Disjoint t u ∧ (∑p∈t,p)=∑p∈u,p ∧
      ∀p∈t∪u,L<p ∧ p.Prime ∧ q.Coprime p ∧ AtPrime ((q:ℤ)^3*n) p

theorem integrality_iff (n : ℤ) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    IsSumOfThreeCubes n ↔ ∃L : ℕ,¬Four n L := by
  constructor
  · intro rep
    refine ⟨0,?_⟩
    rintro ⟨q,_,_,_,no,_⟩
    exact no (scale (one_dvd q) (show GreedyCubeTwists.Rep n 1 by simpa [GreedyCubeTwists.Rep] using rep))
  · rintro ⟨L,excluded⟩
    by_contra no
    obtain ⟨a,b,c,d,_,_,_,all⟩ := CommonCubeTwistPatterns.patterns n adm no
    obtain ⟨B,_,win⟩ := all L
    obtain ⟨j,q,jl,qp,sq,_,_,absent,rough,⟨pat⟩⟩ := win 1 2 (by decide) (by decide) (fun _ => 0) L
    obtain ⟨t,ht,u,hu,ne⟩ := Finset.one_lt_card.mp (show 1<pat.pairs.card from pat.count)
    obtain ⟨tc,ts,td⟩ := pat.data t ht
    obtain ⟨uc,us,ud⟩ := pat.data u hu
    apply excluded
    refine ⟨q,qp,sq,fun l lp ld => (rough l lp ld).1,absent,t,u,tc,uc,
      pat.separate t ht u hu ne,ts.trans us.symm,?_⟩
    intro p hp
    have data := (mem_union.mp hp).elim (td p) (ud p)
    obtain ⟨lo,_,pr,⟨_,cop,rep⟩,_⟩ := data
    exact ⟨jl.trans_lt (Nat.lt_two_pow_self.trans lo),pr,cop,simultaneous pr absent rep⟩

#print axioms integrality_iff
end ThreeCubesResearch.CommonTwistExactCriterion
