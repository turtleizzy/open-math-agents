import Mathlib
import Dec30AxesDirection
import Dec29SwitchGrid

/-! The two-dimensional congruence lattice on prime product scales. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

abbrev Pt := ℤ × ℤ

def area (u v : Pt) := u.1*v.2-u.2*v.1
def len (v : Pt) := max |v.1| |v.2|
def active (v : Pt) := v.1 ≠ 0 ∨ v.2 ≠ 0
def cell (A : Vec) (F : ℕ → Vec) (Y : ℕ) (v : Pt) : Prop :=
  Switch.Lattice A (F (Y^2)) (Y^2) v.1 v.2
def Fits (A : Vec) (F : ℕ → Vec) (L : ℤ) (Y : ℕ) (v : Pt) : Prop :=
  cell A F Y v ∧ len v ≤ L*Y

variable {u v w : Pt}

theorem left (v : Pt) : |v.1| ≤ len v := le_max_left _ _
theorem right (v : Pt) : |v.2| ≤ len v := le_max_right _ _
theorem len_nn (v : Pt) : 0 ≤ len v := (abs_nonneg _).trans (left _)
theorem len_le (h : |v.1| ≤ L) (k : |v.2| ≤ L) : len v ≤ L := max_le h k
theorem active.pos (h : active v) : 0 < len v := h.elim
  (fun e => (abs_pos.mpr e).trans_le (left _))
  (fun e => (abs_pos.mpr e).trans_le (right _))

theorem small_area (a : len u ≤ K) (b : len v ≤ K) : |area u v| ≤ 2*K^2 :=
  Axes.small_det ((left _).trans a) ((right _).trans a)
    ((left _).trans b) ((right _).trans b)

theorem area_flip (h : area u v = 0) : area v u = 0 := by
  unfold area at *
  linear_combination -h

theorem area_trans (a : area u v = 0) (b : area v w = 0) (t : active v) :
    area u w = 0 :=
  sub_eq_zero.mpr (Switch.trans_line (sub_eq_zero.mp a) (sub_eq_zero.mp b) t)

theorem cell.drop (f : Row n F) (h : cell A F Y v) (px : 0 < X) (py : 0 < Y)
    (d : X ∣ Y) : cell A F X v := by
  exact Switch.Lattice.lower h (pow_dvd_pow_of_dvd d 2)
    (fun i => dvd_sub_comm.mp (f.compatible _ _ (pow_pos px 2) (pow_pos py 2)
      (pow_dvd_pow_of_dvd d 2) i))

theorem cell.join (f : Row n F) (hx : cell A F X v) (hy : cell A F Y v)
    (px : 0 < X) (py : 0 < Y) (c : X.Coprime Y) : cell A F (X*Y) v := by
  let R := F ((X*Y)^2)
  have e : Switch.Lattice A R (X^2) v.1 v.2 := Switch.Lattice.lower hx (dvd_refl _)
    (f.compatible _ _ (pow_pos px 2) (by positivity) (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _))
  have g : Switch.Lattice A R (Y^2) v.1 v.2 := Switch.Lattice.lower hy (dvd_refl _)
    (f.compatible _ _ (pow_pos py 2) (by positivity) (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _))
  change (↑((X*Y)^2:ℕ):ℤ) ∣ v.1*RootBarrier.slope A R 2-v.2*RootBarrier.slope A R 1
  rw [mul_pow,Nat.cast_mul]
  exact (c.pow 2 2).isCoprime.mul_dvd e g

def Firm (A : Vec) (F : ℕ → Vec) (C : ℤ) (Y : ℕ) : Prop :=
  ∀ v, cell A F Y v → active v → (Y:ℤ) < C*len v

def Restricted (p q : ℕ) (A : Vec) (F : ℕ → Vec) (K : ℤ) : Prop :=
  ∀ Y : ℕ, Smooth p q Y → ∀ u v : Pt, cell A F Y u → cell A F Y v →
    (Y:ℤ)^2 ∣ K*area u v

#print axioms cell.drop
#print axioms cell.join

end
end Tunnel

end ThreeCubesResearch.QC
