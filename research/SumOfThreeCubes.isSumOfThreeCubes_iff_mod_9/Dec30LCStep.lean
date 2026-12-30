import Dec30LCMoves

/-! Finite recurrence for short cubic lifts on an arbitrary Boolean cube of prime multipliers. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def loadAt (n : ℤ) (T : ℕ → Vec) (C q : ℕ) :=
  min (catalog n T q).card C

theorem cube_step {C : ℕ} (row : Row n T) (bp : 0 < b) (g : Band S s) (d : S.card = 8*a)
    (j : t ≤ R) (big : S.card ≤ L*(R+1-t)) (w : (s+1)*k ≤ h)
    (small : S.card ≤ 8*(2*a+1-k)) (loss : B*(R+k) ≤ 2*a+1-k)
    (fee : (B*8)^k ≤ C) (kp : k ≤ 2*a) :
    ∃ u v z : ℕ, (activeTests n T b h S).card = u+v+z ∧
      2^a*u ≤ S.powerset.card ∧
      v ≤ (activeTests n T b (h+s*t) S).card * L^t ∧
      B^k*z ≤ ∑ I ∈ S.powerset, loadAt n T C (modAt b I) := by
  let F := activeTests n T b h S
  let f (I : Finset ℕ) := label n T h (modAt b I)
  let sat := support n T b S
  let rare (I : Finset ℕ) := I.card ≤ 2*a
  let many (I : Finset ℕ) := R ≤ (sat (f I) \ I).card
  let D := F.filter fun I => ¬ rare I
  have sub (I) (e : I ∈ F) : I ⊆ S := mem_powerset.mp (mem_filter.mp e).1
  have info (I) (e : I ∈ F) : Hit n T (modAt b I) (f I) ∧ Tiny h (modAt b I) (f I) :=
    label_spec (mem_filter.mp e).2
  refine ⟨(F.filter rare).card,(D.filter many).card,(D.filter fun i => ¬ many i).card,?_,?_,?_,?_⟩
  · have c := card_filter_add_card_filter_not (s:=F) rare
    have y := card_filter_add_card_filter_not (s:=D) many
    change F.card = _
    change (F.filter rare).card + D.card = F.card at c
    omega
  · apply sparse _ d
    intro I e
    exact ⟨sub I (mem_filter.mp e).1,(mem_filter.mp e).2⟩
  · apply upward (filter_subset ..) j _ big
    intro I e
    have h₀ : I ∈ F := (mem_filter.mp (mem_filter.mp e).1).1
    obtain ⟨y,z⟩ := info I h₀
    exact ⟨sat (f I) \ I,sdiff_disjoint,(mem_filter.mp e).2,
      fun _ u => enlarge row bp g (sub I h₀) y z u⟩
  apply downward (basket:=fun I => catalog n T (modAt b I)) f sat _ small loss fee kp
  intro I e
  have e₀ := (mem_filter.mp e).1
  have x₀ := (mem_filter.mp e₀).1
  obtain ⟨y,z⟩ := info I x₀
  exact ⟨sub I x₀,(lt_of_not_ge (mem_filter.mp e₀).2).le,Hit.mask row bp g.pr (sub I x₀) y,
    (lt_of_not_ge (mem_filter.mp e).2).le,fun _ r => include_drop row bp g (sub I x₀) y z w r⟩

#print axioms cube_step

end
end ThreeCubesResearch.LC
