import Dec30QCSwellBlock

/-! A larger quadratic test still belongs to the same rank window and detects the terminal prime. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem far_low (g : 3 ≤ G) (b : ℕ) : 3*b ≤ G*(b+100) :=
  Nat.mul_le_mul g (by omega)

theorem far_high (g : 8*G ≤ b) (l : 120 ≤ b) :
    3*(b*(G*(b+100)))+120*(G*(b+100)) ≤ b^3 := by
  have p : (3*b+120)*(G*(b+100)) ≤ 4*b*(G*(2*b)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  rw [← mul_assoc,← add_mul]
  exact p.trans ((show 4*b*(G*(2*b))=8*G*b^2 by ring).le.trans
    ((Nat.mul_le_mul_right _ g).trans_eq (pow_succ' b 2).symm))

theorem far_prime (e : Frame n T S d b k h r W) (x : Trial T S k b q V)
    (g : 3 ≤ G) (l : 8*G ≤ b) (y : Trial T S b (G*(b+100)) i U) :
    ∃ p ∈ S, (p:ℤ)^(2*limit (k*b) b) ∣
      polar (cross (n • W) V) (atDepth T p (2*limit (k*b) b)) := by
  have u := far_low g b
  have t := e.ready.big
  have bh := far_high l (by omega)
  have w := e.ready.wave y.obs y.low (y.high.trans (Nat.pow_le_pow_right (by decide) bh))
    (by omega) (by omega)
  have z := (e.ready.flat e.left (x.wave e.ready) w).1
  have w' : mass S*(2*limit (k*b) b) ≤ 2*b^2 := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ e.ready.cost_le
  have m : 3*b^2 ≤ b*(G*(b+100)) := by
    rw [sq,← mul_assoc,mul_comm 3,mul_assoc]
    exact Nat.mul_le_mul_left _ u
  exact late_prime e.laws.row e.ready.active y.obs z (by omega) y.low

#print axioms far_high
#print axioms far_prime
end
end Swell

end ThreeCubesResearch.QC
