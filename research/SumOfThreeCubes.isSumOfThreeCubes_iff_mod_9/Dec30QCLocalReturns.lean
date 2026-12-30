import Dec30QCLocalObstruct

/-! At every irrational local point the logarithmic lower bound holds infinitely often. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Filter SumOfThreeCubes RootBarrier

def Collapse (T : ℕ → Vec) (p : ℕ) :=
  ∀ᶠ j : ℕ in atTop, ∃ v : Vec, v ≠ 0 ∧ Seven.parallel (p^j) v (T (p^j)) ∧
    (j:ℤ)^700000*sz v^3 ≤ ((p:ℤ)^j)^2

def Recur (T : ℕ → Vec) (p : ℕ) := ∀ a, ∃ j, a ≤ j ∧ Clear T p j

theorem returns (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : ¬ Rotor.RationalAt T p) : Recur T p := by
  intro a
  by_contra! bad
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  obtain ⟨b,k⟩ := eventually_atTop.1 ((guards row hp s nc).and (eventually_ge_atTop a))
  have y (j : ℕ) (e : b ≤ j) : ∃ v, Thin T p j v := by
    have u := bad j (k j e).2
    unfold Clear at u
    push Not at u
    obtain ⟨v,nz,l,m⟩ := u
    exact ⟨v,(k j e).1.window.hp,nz,l,m⟩
  choose! B t using y
  exact Walk.false (show Walk n T p b B from ⟨f,fun j e => (k j e).1,t,Or.inl no⟩)


theorem recur_iff : Recur T p ↔ ¬ Collapse T p := by
  constructor
  · intro y h
    obtain ⟨a,k⟩ := eventually_atTop.1 h
    obtain ⟨j,l,u⟩ := y a
    obtain ⟨v,nz,w,m⟩ := k j l
    exact (u v nz w).not_ge m
  · intro h a
    by_contra! e
    apply h
    filter_upwards [eventually_ge_atTop a] with j x
    have b := e j x
    unfold Clear at b
    push Not at b
    exact b

theorem collapsed_rational (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T)
    (no : ¬ IsSumOfThreeCubes n) (g : Collapse T p) : Rotor.RationalAt T p := by
  by_contra z
  exact (recur_iff.mp (returns row hp s no z)) g

#print axioms returns
#print axioms collapsed_rational

end
end Local

end ThreeCubesResearch.QC
