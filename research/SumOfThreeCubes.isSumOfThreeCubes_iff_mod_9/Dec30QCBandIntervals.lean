import Dec30QCBandDistance

/-! A short observation in either of two widely separated intervals induces a spot in the surrounding strip. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def High (T : ℕ → Vec) (S : Finset ℕ) (a : ℕ) :=
  ∀ q, Supported S q → 2^a ≤ q → q ≤ 2^(a^2) → ∀ v : Vec, v ≠ 0 →
    Seven.parallel q v (T q) → (q:ℤ)^2 < ((a:ℤ)^2)^700000*sz v^3

theorem square_lt (h : 5 ≤ a) : a^2 < 2^a := by
  induction a, h using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [pow_succ (2:ℕ) a]
    nlinarith

set_option exponentiation.threshold 710000 in
theorem spot_of_low (h : 36 ≤ a) (l : a ≤ b) (r : b ≤ 6*a^2) (w : ¬ High T S b) :
    ∃ q v, 2^b ≤ q ∧ q ≤ 2^(b^2) ∧ Spot T S a q v := by
  unfold High at w
  push Not at w
  obtain ⟨q,t,z,y,v,nz,u,k⟩ := w
  have top : b^2 ≤ a^5 := by
    calc
      _ ≤ (6*a^2)^2 := Nat.pow_le_pow_left r _
      _ = 36*a^4 := by ring
      _ ≤ a*a^4 := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  have m := sz_pos nz
  refine ⟨q,v,z,y,t,(Nat.pow_le_pow_left l _).trans_lt
    ((square_lt (by omega)).trans_le z),
    y.trans (pow_le_pow_right₀ (by decide) top),nz,u,?_⟩
  have o : (a:ℤ) ≤ b := by exact_mod_cast l
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) o _) _) (by positivity)).trans k

theorem far (h : 36 ≤ a) (s : K.natAbs ≤ a) (e : q ≤ 2^(a^2)) (f : 2^(6*a^2) ≤ r) :
    K*(q:ℤ)^4 < r := by
  have l : K.natAbs ≤ 2^(a^2) := s.trans
    (Nat.lt_two_pow_self.le.trans (pow_le_pow_right₀ (by decide)
      (le_self_pow₀ (by omega) (by decide))))
  have k : K.natAbs*q^4 < r := by
    calc
      _ ≤ 2^(a^2)*(2^(a^2))^4 := Nat.mul_le_mul l (Nat.pow_le_pow_left e _)
      _ = 2^(5*a^2) := by rw [← pow_mul,← pow_add];congr 1;ring
      _ < 2^(6*a^2) := pow_lt_pow_right₀ (by decide) (by nlinarith)
      _ ≤ r := f
  have y : |K| * (q:ℤ)^4 < r := by rw [← Int.natCast_natAbs]; exact_mod_cast k
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) y

#print axioms spot_of_low
#print axioms far
end
end Band

end ThreeCubesResearch.QC
