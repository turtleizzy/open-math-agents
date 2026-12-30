import Dec30QCLeapEnvelope

/-! The final tracking modulus and the two observation tests fit in a common flat strip. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Frame (n : ℤ) (T : ℕ → Vec) (S : Finset ℕ) (d b k h r : ℕ) (W : Vec) : Prop where
  ready : Ready n T S k b
  laws : Laws n T S d
  last : Last n T S r h W
  big : 100 ≤ k
  initial : d ≤ h
  small : 120000*h ≤ b
  low : 2^(k*b+100*b) ≤ r
  high : r ≤ 2^(k*b+101*b)

structure Test (T : ℕ → Vec) (S : Finset ℕ) (k b q : ℕ) (V : Vec) : Prop where
  obs : Obs T S q (k*b) V
  low : 2^(2*(k*b)+110*b) ≤ q
  high : q ≤ 2^(2*(k*b)+120*b)

def Gap (T : ℕ → Vec) (S : Finset ℕ) (k b : ℕ) :=
  ∀ q, Supported S q → 2^(2*(k*b)+110*b) ≤ q → q ≤ 2^(2*(k*b)+120*b) →
    ∀ v, v ≠ 0 → Seven.parallel q v (T q) → (2:ℤ)^(k*b) < sz v

theorem test (e : ¬ Gap T S k b) : ∃ q v, Test T S k b q v := by
  unfold Gap at e
  push Not at e
  obtain ⟨q,y,l,u,v,z,g,w⟩ := e
  exact ⟨q,v,⟨y,z,g,Box.of_size Nat.prime_two w⟩,l,u⟩

theorem Ready.envelope (e : Ready n T S k b) :
    2*(k*b^2)+120*b^2 ≤ b^3 := by
  have h : 2*k+120 ≤ b := by have := e.huge;omega
  exact (show 2*(k*b^2)+120*b^2=(2*k+120)*b^2 by ring).le.trans
    ((Nat.mul_le_mul_right _ h).trans_eq (pow_succ' b 2).symm)

theorem Ready.small (e : Ready n T S k b) : 2*(k*b)+120*b ≤ b^3 := by
  have t : b ≤ b^2 := le_self_pow₀ e.pos (by decide)
  exact le_trans (by gcongr : 2*(k*b)+120*b ≤ 2*(k*b^2)+120*b^2) e.envelope

theorem Frame.left (e : Frame n T S d b k h r W) : Patch.Wave T b r (n • W) := by
  have y := e.small
  have t := e.ready.small
  exact e.ready.wave e.last.test e.low (e.high.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by omega) (by omega)

theorem Test.wave (x : Test T S k b q V) (e : Ready n T S k b) : Patch.Wave T b q V :=
  e.wave x.obs x.low (x.high.trans (Nat.pow_le_pow_right (by decide) e.small)) (by omega) (by omega)

theorem Test.late (x : Test T S k (b^2) q V) (e : Ready n T S k b) : Patch.Wave T b q V := by
  have z : b ≤ b^2 := le_self_pow₀ e.pos (by decide)
  exact e.wave x.obs x.low (x.high.trans (Nat.pow_le_pow_right (by decide) e.envelope))
    (by omega) (by omega)

#print axioms test
#print axioms Frame.left
#print axioms Test.wave
#print axioms Test.late
end
end Leap

end ThreeCubesResearch.QC
