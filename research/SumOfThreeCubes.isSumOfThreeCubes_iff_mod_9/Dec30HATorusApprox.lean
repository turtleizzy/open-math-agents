import Dec30HATorusDrop

/-! Simultaneous phase control with one common multiplier and a modulus avoiding M, uniformly in every finite dimension. -/
namespace ThreeCubesResearch.HA.Torus

open Finset AddChar ZMod
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {B M H L K t m i j N d r a b : ℕ}

variable {S : Finset ℕ} {Z : ℕ → ℤ} {X R s u h : ℕ} {l : ℤ}


def scale : ℕ → ℕ
  | 0 => 24
  | j+1 => scale j * jump (j+1)

theorem scale_min (m : ℕ) : 24 ≤ scale m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scale]
    exact ih.trans (Nat.le_mul_of_pos_right _ (by unfold jump;omega))

theorem solve (M X R : ℕ) (Z : ℕ → ℤ) (xp : 2*M+1 ≤ X) (mp : 0 < M) (S : Finset ℕ)
    (u : 4*S.card+4 ≤ X) (sp : 0 < s) (r : scale S.card*s ≤ R) :
    GoodAt M X R s S Z := by
  have go (m : ℕ) (S : Finset ℕ) (s : ℕ) (a : S.card=m) (w : 4*m+4 ≤ X)
      (b : 0 < s) (e : scale m*s ≤ R) : GoodAt M X R s S Z := by
    induction m generalizing S s with
    | zero =>
      rcases slice M X R s S Z xp mp (by omega) b e with k|⟨f,i,z,hi,_⟩
      · exact k
      have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
      omega
    | succ m ih =>
      have vr := (Nat.mul_le_mul_right _ (scale_min (m+1))).trans e
      rcases slice M X R s S Z xp mp (by omega) b vr with y|y
      · exact y
      rw [a] at y
      apply relay y (by omega) b (by omega)
      intro i v
      rw [scale,mul_assoc] at e
      exact ih (S.erase i) _ (by rw [card_erase_of_mem v,a];omega) (by omega)
        (Nat.mul_pos (by unfold jump;omega) b) e
  exact go _ _ _ rfl u sp r

theorem simultaneous (M X m : ℕ) (Z : ℕ → ℤ) (xp : 2*M+1 ≤ X)
    (mp : 0 < M) (s : 4*m+4 ≤ X) :
    GoodAt M X (scale m) 1 (range m) Z :=
  solve M X (scale m) Z xp mp _ (by simpa using s) (by decide) (by simp)

#print axioms simultaneous

end
end ThreeCubesResearch.HA.Torus
