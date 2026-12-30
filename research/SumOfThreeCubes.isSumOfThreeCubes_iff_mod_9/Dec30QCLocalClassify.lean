import Dec30QCLocalSmall
import Dec30QCTunnelCriterion

/-! At a noncube level, a rational relation on the local gradient is equivalent to a rational local point. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Filter RootBarrier SumOfThreeCubes

theorem local_iff (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T)
    (nc : ∀ z : ℤ, z^3 ≠ n) : Rotor.RationalAt T p ↔ ¬ Free T p :=
  ⟨rational_relation row hp,relation_rational row hp s nc⟩

theorem collapse_iff (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T)
    (no : ¬ IsSumOfThreeCubes n) : Collapse T p ↔ Rotor.RationalAt T p := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  exact ⟨collapsed_rational row hp s no,fun d =>
    relation_collapse row hp s nc (rational_relation row hp d)⟩

attribute [local instance] Rotor.threeSize
variable {S : Rotor.Base}

theorem three_relations (row : Row n T) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : ∀ j, ¬ Free T (S.p j)) :
    ∃ Z : Vec, cube Z=n ∧ Rotor.Joint T 1 Z :=
  Tunnel.three (P:=S) row s nc (fun j => relation_rational row (S.prime j) s nc (f j))

theorem exceptional (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (P : Rotor.Base) : ∃ j, Recur T (P.p j) ∧ Free T (P.p j) := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  by_contra! h
  apply no
  apply Tunnel.represents
  refine ⟨T,P,row,s,fun j => ?_⟩
  by_contra y
  exact y (relation_rational row (P.prime j) s nc (h j (returns row (P.prime j) s no y)))

#print axioms local_iff
#print axioms collapse_iff
#print axioms three_relations
#print axioms exceptional
end
end Local

end ThreeCubesResearch.QC
