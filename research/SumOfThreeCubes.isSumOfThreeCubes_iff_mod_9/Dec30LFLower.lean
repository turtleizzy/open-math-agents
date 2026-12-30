import Dec30LFCancel
import Dec30QCRayAxes

/-! A sharp homogeneous estimate on any divisor controls every primitive observation on a larger modulus. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open QC.Kit

/-- Cost of passing from tangent separation to a lower bound on primitive directions. -/
def loss (n C : ℤ) := C^2*|n|^6*24^3

theorem loss_pos (nz : n ≠ 0) (c : 0 < C) : 0 < loss n C := by
  unfold loss
  positivity

theorem Touch.large (h : Touch n B X V) (v : Prim V) (nz : n ≠ 0)
    (u : QC.Kit.Bounds C B X) :
    (B:ℤ)^2 ≤ loss n C * sz V^3 := by
  obtain ⟨W,e,w,f⟩ := transversal v.ne
  have s : n • W ≠ 0 := by
    obtain ⟨i,p⟩ := exists_coord e
    intro t
    exact mul_ne_zero nz p (congrFun t i)
  have j : (B:ℤ) ∣ 3*Stride.polar (n • W) X := by
    rw [show Stride.polar (n • W) X = n*Stride.polar W X by simp [Stride.polar];ring]
    exact dvd_mul_of_dvd_right (h.polar v w) 3
  have a := u.2 _ s j
  rw [sc_sz] at a
  apply (pow_le_pow_left₀ (Int.natCast_nonneg _) a 2).trans
  have l := pow_le_pow_left₀ (sq_nonneg _) f 3
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ C^2*|n|^6)]

theorem Touch.replace (h : Touch n B X V) (c : FX.Mesh.congr B X Y) :
    Touch n B Y V := by
  have f (i) : (X i:ZMod B) = Y i := sub_eq_zero.mp (by
    rw [←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact c i)
  intro i
  have u := h i
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at u ⊢
  unfold dot at u ⊢
  push_cast at u ⊢
  simp only [f] at u
  exact u

theorem Touch.part (h : Touch n B X V) (v : Prim V) (nz : n ≠ 0)
    (d : D ∣ B) (c : FX.Mesh.congr D X Y) (u : QC.Kit.Bounds C D Y) :
    (D:ℤ)^2 ≤ loss n C * sz V^3 :=
  ((h.down d).replace c).large v nz u

#print axioms Touch.part

end
end ThreeCubesResearch.LF
