import Dec30QCLocalSteady

/-! Two equivalent criteria using observations at three prescribed odd primes. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open SumOfThreeCubes RootBarrier

attribute [local instance] Rotor.threeSize

theorem via_relations (n : ℤ) (P : Rotor.Base) :
    IsSumOfThreeCubes n ↔ ∃ T, Row n T ∧ Slow 1 3 T ∧ ∀ j, ¬ Free T (P.p j) := by
  constructor
  · intro e
    obtain ⟨T,r,s,c⟩ := Tunnel.constant P e
    exact ⟨T,r,s,fun j => rational_relation r (P.prime j) (c j)⟩
  rintro ⟨T,r,s,g⟩
  by_contra no
  obtain ⟨j,_,h⟩ := exceptional r s no P
  exact g j h

def Search (n : ℤ) (P : Rotor.Base) :=
  ∃ T, Row n T ∧ Slow 1 3 T ∧ ∀ j, Collapse T (P.p j)

theorem via_short (n : ℤ) (P : Rotor.Base) : IsSumOfThreeCubes n ↔ Search n P := by
  constructor
  · intro e
    obtain ⟨U,h,z⟩ := nonzero_repr e
    refine ⟨fun _ => U,⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [h]⟩,
      ⟨sz U^3,0,?_⟩,fun j => steady (P.prime j) z⟩
    intro q hq
    exact le_mul_of_one_le_right (pow_nonneg (sz_nonneg _) _)
      (one_le_pow₀ (by exact_mod_cast hq))
  rintro ⟨T,r,s,g⟩
  by_contra no
  obtain ⟨j,h,_⟩ := exceptional r s no P
  exact (recur_iff.mp h) (g j)

theorem short_criterion (P : Rotor.Base) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Search n P := by
  refine ⟨fun f n h => (via_short n P).mp ((f n).mpr h),?_⟩
  intro f n
  exact ⟨mod_9_of_isSumOfThreeCubes n,fun h => (via_short n P).mpr (f n h)⟩

#print axioms via_relations
#print axioms via_short
#print axioms short_criterion
end
end Local

end ThreeCubesResearch.QC
