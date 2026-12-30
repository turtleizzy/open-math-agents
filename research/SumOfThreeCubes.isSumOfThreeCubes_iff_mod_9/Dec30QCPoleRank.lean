import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Monomial bounds and the necessary rank drop when two spaces differ by a rational multiplier. -/
namespace ThreeCubesResearch.QC

namespace Pole.Rank

theorem indices (k a b c : ℕ) (hk : 5 ≤ k) (hc : c ≤ 2) :
    (min a b ≤ 1 ∧ a+2*b ≤ 2*k ∧ 2*a+b+2*c ≤ 2*k) ↔
      (a=0 ∧ b≤k) ∨ (a=1 ∧ b<k) ∨ (b=0 ∧ 2≤a ∧ a≤k-c) ∨
        (b=1 ∧ 2≤a ∧ a<k-c) := by omega

def size (k c : ℕ) : ℕ := (k+1)+k+(k-c-1)+(k-c-2)

theorem dimensions (k : ℕ) (hk : 5 ≤ k) :
    size k 0 + size k 1 + size k 2 = 12*k-12 := by
  unfold size
  omega

theorem ranks :
    12*16-12-162=18 ∧ 12*30-12-162*2=24 ∧
    12*16-162>24 ∧ 12*30-162*2>24 := by norm_num

theorem rank_drop {W V Z : Type*} [Zero V] [AddZeroClass Z]
    (P : W → V → Z) (h : ∀w, P w 0 = 0) (T : W → V)
    (ht : ∀f g, P f (T g) = P g (T f)) (f g : W) (hf : T f ≠ 0) :
    ¬Function.Injective (fun x : V × V => P f x.1 + P g x.2) := by
  intro hi
  have he : (T g, (0:V)) = (0, T f) := hi (by simp [h,ht f g])
  exact hf (congrArg Prod.snd he.symm)

#print axioms indices
#print axioms dimensions
#print axioms ranks
#print axioms rank_drop

end Pole.Rank

end ThreeCubesResearch.QC
