import Dec30QCReturnBridge

/-! At the critical compatible height, a prime with no rational gradient relation returns infinitely often to the logarithmic lower bound. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Filter SumOfThreeCubes RootBarrier

def Clear (T : ℕ → Vec) (p j : ℕ) : Prop :=
  ∀ v : Vec, v ≠ 0 → Seven.parallel (p^j) v (T (p^j)) →
    ((p:ℤ)^j)^2 < (j:ℤ)^700000*sz v^3

theorem infinitely (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Free T p) (a : ℕ) : ∃ j : ℕ, a ≤ j ∧ Clear T p j := by
  by_contra! bad
  obtain ⟨b,k⟩ := eventually_atTop.1 ((good row hp s no f).and (eventually_ge_atTop a))
  have y (j : ℕ) (e : b ≤ j) : ∃ v, Thin T p j v := by
    have u := bad j (k j e).2
    unfold Clear at u
    push Not at u
    obtain ⟨v,nz,l,m⟩ := u
    exact ⟨v,(k j e).1.window.hp,nz,l,m⟩
  choose! B t using y
  exact Run.false (show Run n T p b B from ⟨f,fun j e => (k j e).1,t⟩)

theorem small_criterion (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T) (f : Free T p)
    (small : ∀ᶠ j : ℕ in atTop, ∃ v : Vec, v ≠ 0 ∧ Seven.parallel (p^j) v (T (p^j)) ∧
      (j:ℤ)^700000*sz v^3 ≤ ((p:ℤ)^j)^2) :
    IsSumOfThreeCubes n := by
  by_contra no
  obtain ⟨a,k⟩ := eventually_atTop.1 small
  obtain ⟨j,l,y⟩ := infinitely row hp s no f a
  obtain ⟨v,nz,w,m⟩ := k j l
  exact (y v nz w).not_ge m

#print axioms infinitely
#print axioms small_criterion
end
end Return

end ThreeCubesResearch.QC
