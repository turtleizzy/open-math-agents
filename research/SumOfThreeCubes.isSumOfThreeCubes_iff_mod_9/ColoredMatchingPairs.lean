import ShortColoredIntervals
import Mathlib.Algebra.Order.Chebyshev

/-! Equal-sum pairs whose endpoints share a color. Different pairs may
use different colors, saving a full factor of the number of colors. -/
noncomputable section
namespace ThreeCubesResearch.ColoredMatchingPairs
open Finset
open scoped Classical

def monochrome {M : ℕ} (A : Finset ℕ) (f : ℕ → Fin M) :=
  (univ : Finset (Fin M)).biUnion fun c => (A.filter fun x => f x=c).powersetCard 2

theorem energy {M : ℕ} (A : Finset ℕ) (f : ℕ → Fin M) :
    A.card^2≤M*(2*(monochrome A f).card+A.card) := by
  let C (c : Fin M) := A.filter fun x => f x=c
  have distinct : Set.PairwiseDisjoint (↑(univ : Finset (Fin M))) (fun c => (C c).powersetCard 2) := by
    intro c _ d _ ne
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<t.card by omega)
    exact ne (((mem_filter.mp (sub hx)).2).symm.trans ((mem_filter.mp ((mem_powersetCard.mp hu).1 hx)).2))
  have total : A.card=∑c : Fin M,(C c).card := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have pairs : (monochrome A f).card=∑c : Fin M,(C c).card.choose 2 := by
    dsimp only [monochrome]
    rw [card_biUnion distinct]
    simp only [card_powersetCard,C]
  have iden (n : ℕ) : n^2=2*n.choose 2+n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith only [ih]
  have cs : (∑c : Fin M,(C c).card)^2≤M*∑c : Fin M,(C c).card^2 := by
    simpa only [card_univ,Fintype.card_fin,Nat.cast_id] using
      (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun c : Fin M => (C c).card))
  calc A.card^2=(∑c : Fin M,(C c).card)^2 := congrArg (fun k : ℕ => k^2) total
       _ ≤ _ := cs
       _ = _ := by simp_rw [iden];rw [sum_add_distrib,←mul_sum,←pairs,←total]

theorem equal {M : ℕ} (A : Finset ℕ) (f : ℕ → Fin M) (s W h : ℕ) (wp : 0<W) (mp : 0<M)
    (bound : ∀x∈A,s≤x ∧ x<s+W) (dense : 2*M≤A.card) (room : 8*M*W*h≤A.card^2) :
    ∃ S : ℕ,∃ F : Finset (Finset ℕ),h≤F.card ∧
      (∀t∈F,t⊆A ∧ t.card=2 ∧ (∑x∈t,x)=S ∧ ∀x∈t,∀y∈t,f x=f y) ∧
      ∀t∈F,∀u∈F,t≠u → Disjoint t u := by
  let P := monochrome A f
  have en := energy A f
  have dn : 2*M*A.card≤A.card^2 := by simpa [pow_two] using Nat.mul_le_mul_right A.card dense
  have high : 2*W*h≤P.card := by
    apply (Nat.mul_le_mul_left_iff (show 0<4*M by positivity)).mp
    dsimp [P]
    nlinarith only [en,dn,room]
  have members (t) (ht : t∈P) : t⊆A ∧ t.card=2 ∧ ∀x∈t,∀y∈t,f x=f y := by
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp ht
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hc
    exact ⟨sub.trans (filter_subset ..),card,fun _ hx _ hy => ((mem_filter.mp (sub hx)).2).trans
      ((mem_filter.mp (sub hy)).2).symm⟩
  let val (t : Finset ℕ) := ∑x∈t,x
  let vals := Ico (2*s) (2*(s+W))
  have maps (t) (ht : t∈P) : val t∈vals := by
    obtain ⟨sub,card,_⟩ := members t ht
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp card
    have ab := bound a (sub (by simp))
    have bb := bound b (sub (by simp))
    have nb : a∉({b} : Finset ℕ) := by simpa using ne
    simp only [val,sum_insert nb,sum_singleton]
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have vc : vals.card=2*W := by simp [vals,Nat.mul_add]
  have inhabited : vals.Nonempty := card_pos.mp (vc ▸ (by omega : 0<2*W))
  obtain ⟨S,_,size⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps inhabited (vc ▸ high)
  let F := P.filter fun t => val t=S
  have specs (t) (ht : t∈F) := members t (mem_filter.mp ht).1
  refine ⟨S,F,size,fun t ht => ⟨(specs t ht).1,(specs t ht).2.1,(mem_filter.mp ht).2,(specs t ht).2.2⟩,?_⟩
  intro t ht u hu ne
  exact ShortColoredIntervals.pairs_disjoint (specs t ht).2.1 (specs u hu).2.1
    (((mem_filter.mp ht).2).trans ((mem_filter.mp hu).2).symm) ne

#print axioms energy
#print axioms equal
end ThreeCubesResearch.ColoredMatchingPairs
