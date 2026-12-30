import Dec30QCSwellUniform

/-! One common test interval suffices for three consecutive height parameters. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Wide (T : ℕ → Vec) (S : Finset ℕ) (G k : ℕ) :=
  ∀ q, Supported S q → 2^((3*k+116)*(G*(k+100))) ≤ q →
    q ≤ 2^((3*k+120)*(G*(k+100))) →
      ∀ v, v ≠ 0 → Seven.parallel q v (T q) → (2:ℤ)^(2*k*(G*(k+100))) < sz v

theorem block (w : ¬ Wide T S G k) (l : k ≤ j) (u : j ≤ k+2) :
    ∃ q v, Trial T S j (G*(k+100)) q v := by
  unfold Wide at w
  push Not at w
  obtain ⟨q,y,m,n,v,z,g,t⟩ := w
  refine ⟨q,v,⟨y,z,g,(Box.of_size Nat.prime_two t).mono ?_⟩,?_,?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l)
  · apply le_trans _ m
    apply Nat.pow_le_pow_right (by decide)
    rw [← mul_assoc 3 j,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  apply n.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_assoc 3 j,← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem bfloor (g : 1 ≤ G) (k : ℕ) : k ≤ G*(k+100) :=
  (show k ≤ k+100 by omega).trans (Nat.le_mul_of_pos_left _ g)

#print axioms block
end
end Swell

end ThreeCubesResearch.QC
