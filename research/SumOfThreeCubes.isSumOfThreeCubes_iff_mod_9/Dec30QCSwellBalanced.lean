import Dec30QCSwellBounds

/-! The same recurrent window controls the full gradient line, every tangent vector and the number of independent short tangent directions. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Balanced (S : Finset ℕ) (b q : ℕ) (X : Vec) : Prop where
  normal : ∀ v, v ≠ 0 → Track q 1 v X → (2:ℤ)^(root S b) < sz v
  tangent : ∀ v, v ≠ 0 → (q:ℤ) ∣ 3*polar v X → (2:ℤ)^(base S b) < sz v
  full : frame (fun w => (q:ℤ) ∣ polar w X) ((2:ℤ)^(top S b))

theorem OpenBand.balanced (e : OpenBand T S b) (x : Supported S q)
    (l : 2^(3*b^2) ≤ q) (u : q ≤ 2^(3*b^2+b))
    (t : 2*slope S+10 ≤ b) (nn : n ≠ 0) (h : Fit 2 b n)
    (row : Row n T) : Balanced S b q (T q) := by
  have m := cube_mod row x.pos
  have z := e.limited x l u t nn h m
  exact ⟨fun _ nz d => e.normal x l u t nn h m nz d,
    fun _ nz d => spread x.pos l u t z nz d,
    tangent_frame x.pos (by positivity) (by positivity) (low l) (high u t).1 z⟩

theorem simultaneous (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (j : ℕ) :
    ∃ b, j ≤ b ∧ ∀ q, Supported S q → 2^(3*b^2) ≤ q → q ≤ 2^(3*b^2+b) →
      Balanced S b q (T q) := by
  have nz : n ≠ 0 := fun h => no ⟨0,0,0,by simp [h]⟩
  obtain ⟨b,l,e⟩ := window row s no f (max j (max n.natAbs (2*slope S+10)))
  exact ⟨b,by omega,fun _ x m y => e.balanced x m y (by omega) nz
    ((Local.fit Nat.prime_two n).mono (by omega)) row⟩

#print axioms OpenBand.balanced
#print axioms simultaneous
end
end Swell

end ThreeCubesResearch.QC
