import Dec30QCRimPair

/-! The modulus after a last tracking depth supplies a long simultaneous interval of polynomial lower bounds. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Interval (T : ℕ → Vec) (S : Finset ℕ) (k b : ℕ) :=
  ∀ q, Supported S q → 2^((4*k+1)*b) ≤ q → q ≤ 2^((6*k+1)*b) →
    ∀ v, v ≠ 0 → Seven.parallel q v (T q) → (2:ℤ)^(k*b) < sz v

theorem Last.interval (l : Last n T S r h W) (e : Laws n T S a)
    (b0 : a ≤ h) (hr : 2^g ≤ r) (tr : r < 2^(g+1))
    (big : 10000*h+6*k+3 < b)
    (lo : g < (3*k+1)*b) (hi : (3*k+1)*b ≤ g+3*k+1) :
    Interval T S k b := by
  have y : 10000*h+3*(k*b) < g := by nlinarith
  have z : g+1+k*b ≤ (4*k+1)*b := by nlinarith
  have t : a+3*h+(6*k+1)*b < g*2 := by nlinarith
  intro q w m n v x p
  by_contra! bad
  have u : Obs T S q (k*b) v := ⟨w,x,p,Box.of_size Nat.prime_two bad⟩
  exact l.gap e u hr tr b0 y ((Nat.pow_le_pow_right (by decide) z).trans m) n t

theorem Last.after (l : Last n T S r h W) (e : Laws n T S a)
    (b0 : a ≤ h) (big : 10000*h+6*k+3 ≤ j) (m : 2^((3*k+1)*j) ≤ r) :
    ∃ b, j ≤ b ∧ Interval T S k b := by
  let g := Nat.log 2 r
  have hr : 2^g ≤ r := Nat.pow_log_le_self _ l.test.pos.ne'
  have tr : r < 2^(g+1) := Nat.lt_pow_succ_log_self (by decide) _
  have u : (3*k+1)*j < g+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (m.trans_lt tr)
  let b := g/(3*k+1)+1
  have y : g < (3*k+1)*b := by
    unfold b
    exact Nat.lt_mul_div_succ g (show 0 < 3*k+1 by omega)
  have z : (3*k+1)*b ≤ g+3*k+1 := by
    unfold b
    rw [mul_add,mul_one]
    have w := Nat.mul_div_le g (3*k+1)
    omega
  have j0 : j < b := lt_of_mul_lt_mul_left
    (show (3*k+1)*j < (3*k+1)*b by omega) (Nat.zero_le _)
  exact ⟨b,j0.le,l.interval e b0 hr tr (by omega) y z⟩

#print axioms Last.interval
#print axioms Last.after
end
end Rim

end ThreeCubesResearch.QC
