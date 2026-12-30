import Dec29FXMeshLevel
import Dec28SpinFrame

/-! A congruence from a pure cubic field has three independent short vectors. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

def val (w : Vec) (t : ℤ) := w 0 + w 1*t + w 2*t^2

def rot (c : ℤ) (w : Vec) : Vec := ![c*w 2,w 0,w 1]

def loss (c : ℤ) := |c|+1

variable {c t L : ℤ} {q : ℕ} {w : Vec}

theorem rot_dvd (h : (q:ℤ) ∣ t^3-c) (d : (q:ℤ) ∣ val w t) :
    (q:ℤ) ∣ val (rot c w) t := by
  rw [show val (rot c w) t = t*val w t - w 2*(t^3-c) by simp [val,rot];ring]
  exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right h _)

theorem loss_one (c : ℤ) : 1 ≤ loss c := by unfold loss;have := abs_nonneg c;omega

theorem rot_sz (c : ℤ) (w : Vec) : sz (rot c w) ≤ loss c * sz w := by
  have a := sz_nonneg w
  have b : sz w ≤ loss c * sz w := le_mul_of_one_le_left a (loss_one c)
  apply bound
  intro i
  fin_cases i
  · change |c*w 2| ≤ _
    rw [abs_mul]
    exact mul_le_mul (by unfold loss;have := abs_nonneg c;omega) (coord _ _) (abs_nonneg _) (by unfold loss;have := abs_nonneg c;omega)
  · exact (coord w 0).trans b
  · exact (coord w 1).trans b

theorem rot_det (hc : ¬∃ z : ℤ, z^3=c) (nw : w ≠ 0) :
    det w (rot c w) (rot c (rot c w)) ≠ 0 := by
  convert Spin.nonzero_norm hc nw using 1
  simp [det,dot,cross,rot,NormGrid.N]
  ring

theorem small_val [NeZero q] (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) (t : ℤ) :
    ∃ w, (q:ℤ) ∣ val w t ∧ sz w ≤ L ∧ w ≠ 0 := by
  let f : Grid L → ZMod q := fun x => (val (point x) t : ZMod q)
  have coll : ¬Function.Injective f := by
    intro inj
    have s := Int.ofNat_le.mpr (Fintype.card_le_of_injective f inj)
    simp only [Grid,Fintype.card_fin,Fintype.card_fun,ZMod.card,Nat.cast_pow,
      Int.toNat_of_nonneg (by omega : 0 ≤ L+1)] at s
    exact (pow_lt_pow_left₀ (by omega : L < L+1) (by omega) (by decide : (3:ℕ)≠0)).not_ge
      (s.trans lo)
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨x,y,eq,ne⟩ := coll
  refine ⟨point x-point y,?_,bound ?_,?_⟩
  · rw [show val (point x-point y) t=val (point x) t-val (point y) t by simp [val];ring]
    exact (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp eq.symm))
  · intro i
    change |((x i).val:ℤ)-(y i).val| ≤ L
    exact abs_le.mpr (by omega)
  · intro h0
    have u := sub_eq_zero.mp h0
    apply ne
    ext i
    exact_mod_cast (show ((x i).val:ℤ)=((y i).val:ℤ) from congrFun u i)

theorem val_frame (hc : ¬∃ z : ℤ, z^3=c) (hq : 0 < q) (h : (q:ℤ) ∣ t^3-c)
    (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) :
    frame (fun w => (q:ℤ) ∣ val w t) (loss c ^ 2 * L) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨w,d,s,nw⟩ := small_val lp lo t
  have a := loss_one c
  have b : L ≤ loss c * L := le_mul_of_one_le_left (by omega) a
  have y := (rot_sz c w).trans (mul_le_mul_of_nonneg_left s (show 0 ≤ loss c by omega))
  rw [sq,mul_assoc]
  have z := (rot_sz c (rot c w)).trans (mul_le_mul_of_nonneg_left y (by omega))
  have l := mul_le_mul_of_nonneg_left b (show 0 ≤ loss c by omega)
  exact ⟨w,_,_,d,rot_dvd h d,rot_dvd h (rot_dvd h d),s.trans (b.trans l),y.trans l,z,rot_det hc nw⟩

#print axioms val_frame

end Kit

end ThreeCubesResearch.QC
