import Dec30QCPatchRank

/-! Integer height estimates tracking the degree in a tangent direction separately from the coefficient height. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}

structure Weights where
  L : ℤ
  V : ℤ
  B : ℤ
  m : ℤ
  l : ℤ
  lc : 1000 ≤ L
  pv : 1 ≤ V
  pb : 1 ≤ B

variable {α : Weights}

theorem Weights.one (α : Weights) : 1 ≤ α.L := (by decide : (1:ℤ) ≤ 1000).trans α.lc
theorem Weights.pl (α : Weights) : 0 < α.L := lt_of_lt_of_le (by decide) α.one
theorem Weights.pv' (α : Weights) : 0 < α.V := lt_of_lt_of_le (by decide) α.pv
theorem Weights.pb' (α : Weights) : 0 < α.B := lt_of_lt_of_le (by decide) α.pb

def Bnd (α : Weights) (i j : ℕ) (x : ℤ) := |x| ≤ α.L^i*α.V^j

theorem Bnd.base (α : Weights) (e : |x| ≤ 1000) : Bnd α 1 0 x := by
  simpa [Bnd] using e.trans α.lc

theorem Bnd.low (α : Weights) (e : |x| ≤ α.L) : Bnd α 1 0 x := by simpa [Bnd]
theorem Bnd.high (α : Weights) (e : |x| ≤ α.V) : Bnd α 0 1 x := by simpa [Bnd]

theorem Bnd.mono (h : Bnd α i j x) (e : i ≤ k) : Bnd α k j x :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ α.one e)
    (pow_nonneg α.pv'.le _))

theorem Bnd.neg (h : Bnd α i j x) : Bnd α i j (-x) := by simpa [Bnd] using h

theorem Bnd.mul (h : Bnd α i j x) (f : Bnd α k r y) : Bnd α (i+k) (j+r) (x*y) := by
  rw [Bnd,abs_mul,pow_add,pow_add]
  exact (mul_le_mul h f (abs_nonneg _) ((abs_nonneg _).trans h)).trans_eq (by ring)

theorem Bnd.pow (h : Bnd α i j x) (n : ℕ) : Bnd α (i*n) (j*n) (x^n) := by
  rw [Bnd,abs_pow,pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem Bnd.add (h : Bnd α i j x) (f : Bnd α k j y) : Bnd α (max i k+1) j (x+y) := by
  have q := h.mono (le_max_left i k)
  have p := f.mono (le_max_right i k)
  apply ((abs_add_le _ _).trans (add_le_add q p)).trans
  rw [← two_mul,pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_right ((by decide : (2:ℤ) ≤ 1000).trans α.lc)
    ((abs_nonneg _).trans p)

theorem Bnd.sub (h : Bnd α i j x) (f : Bnd α k j y) : Bnd α (max i k+1) j (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add f.neg

#print axioms Bnd.add
#print axioms Bnd.mul

end
end Return

end ThreeCubesResearch.QC
