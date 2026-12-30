import Dec30QCSwellReturn

/-! Centering the quadratic interval places its endpoints at standard powers independent of the support. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def normG (P : ℕ) := 9*P^2
def center (P k : ℕ) := P*(3*k+209)

theorem center_low (P k : ℕ) :
    (3*k+116)*(normG P*(k+100)) ≤ 3*(center P k)^2 := by
  rw [show 3*(center P k)^2=(3*k+116)*(normG P*(k+100))+(18*k+26643)*P^2 by
    unfold center normG
    ring]
  exact Nat.le_add_right _ _

theorem center_high {P : ℕ} (p : 0 < P) (l : 2000 ≤ k) :
    3*(center P k)^2+center P k ≤ (3*k+120)*(normG P*(k+100)) := by
  have g := Nat.mul_le_mul_right (3*k+209) (le_self_pow₀ p (by decide : (2:ℕ) ≠ 0))
  have y := Nat.mul_le_mul_right (P^2) (show 3*k+209+23043 ≤ 18*k by omega)
  unfold center normG
  nlinarith only [g,y]

theorem center_loss (P k : ℕ) :
    240*(normG P*(k+100)) ≤ 2160*P*center P k := by
  rw [show 240*(normG P*(k+100))=2160*P^2*(k+100) by unfold normG;ring,
    show 2160*P*center P k=2160*P^2*(3*k+209) by unfold center;ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem square_cost (f : Active T S) : sizeCost S (normG (100000000*mass S)) := by
  have g := mass_pos f
  unfold sizeCost normG
  nlinarith only [le_self_pow₀ (show 1 ≤ mass S from g) (by decide : (2:ℕ) ≠ 0)]

#print axioms center_low
#print axioms center_high
#print axioms center_loss
#print axioms square_cost
end
end Swell

end ThreeCubesResearch.QC
