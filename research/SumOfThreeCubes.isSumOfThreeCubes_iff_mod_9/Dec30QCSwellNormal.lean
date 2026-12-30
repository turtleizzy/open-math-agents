import Dec30QCSwellFrame

/-! Separation of the full modular gradient line, including its singular factors at primes of the target. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def root (S : Finset ℕ) (b : ℕ) := 2*b^2-(slope S+1)*b
def top (S : Finset ℕ) (b : ℕ) := b^2+(slope S+10)*b
def base (S : Finset ℕ) (b : ℕ) := b^2-(2*slope S+10)*b

theorem width (u : 2*slope S+10 ≤ b) : (2*slope S+10)*b ≤ b^2 := by
  rw [sq]
  exact Nat.mul_le_mul_right _ u

theorem OpenBand.normal (e : OpenBand T S b) (x : Supported S q)
    (l : 2^(3*b^2) ≤ q) (u : q ≤ 2^(3*b^2+b))
    (t : 2*slope S+10 ≤ b) (nn : n ≠ 0) (h : Fit 2 b n)
    (m : cube (T q) ≡ n [ZMOD (q:ℤ)^1]) (nz : v ≠ 0)
    (d : Track q 1 v (T q)) : (2:ℤ)^(root S b) < sz v := by
  have p := d.parallel m
  rw [pow_one] at p
  by_contra! bad
  have z := (e q x l u _ (smul_ne_zero nn nz) p)
  rw [sc_sz] at z
  have y : (2:ℤ)^(3*b^2) ≤ q := by exact_mod_cast l
  have a : |n| * sz v ≤ (2:ℤ)^(b+root S b) := by
    rw [pow_add]
    exact mul_le_mul h.le bad (sz_nonneg _) (by positivity)
  have f := z.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sz_nonneg _)) a 3) (by positivity))
  apply f.not_ge
  apply le_trans _ (pow_le_pow_left₀ (by positivity) y 2)
  have k := width t
  rw [add_mul] at k
  rw [← pow_mul,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ (by decide)
  unfold root
  rw [add_mul (slope S) 1,one_mul]
  rw [mul_assoc] at k
  omega

theorem OpenBand.limited (e : OpenBand T S b) (x : Supported S q)
    (l : 2^(3*b^2) ≤ q) (u : q ≤ 2^(3*b^2+b))
    (t : 2*slope S+10 ≤ b) (nn : n ≠ 0) (h : Fit 2 b n)
    (m : cube (T q) ≡ n [ZMOD (q:ℤ)^1]) :
    Limited q (T q) ((2:ℤ)^(root S b)) := by
  intro v w r s z
  rw [← pow_one (q:ℤ)] at r s
  exact (e.normal x l u t nn h m z (Local.cross_track r s)).le

#print axioms OpenBand.normal
#print axioms OpenBand.limited
end
end Swell

end ThreeCubesResearch.QC
