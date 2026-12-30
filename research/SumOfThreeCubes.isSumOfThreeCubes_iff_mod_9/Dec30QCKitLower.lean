import Dec30QCKitTransfer

/-! The same construction bounds the shortest nonzero direction. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {R : Rows} {s c D t : ℤ} {u v w x : Vec} {q : ℕ}

theorem val_det (hu : (q:ℤ) ∣ val u t) (hv : (q:ℤ) ∣ val v t) (hw : (q:ℤ) ∣ val w t) :
    (q:ℤ) ∣ det u v w := by
  let a : Vec := ![1,0,0]
  have f : det u v w * val a t = det a v w * val u t +
      det u a w * val v t + det u v a * val w t := by
    unfold val
    linear_combination cramer u v w a 0 + t*cramer u v w a 1 + t^2*cramer u v w a 2
  rw [show val a t = 1 by simp [a,val],mul_one] at f
  rw [f]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _))
    (dvd_mul_of_dvd_right hw _)

theorem val_lower (hc : ¬∃ z : ℤ, z^3=c) (ht : (q:ℤ) ∣ t^3-c)
    (h : (q:ℤ) ∣ val w t) (nw : w ≠ 0) :
    (q:ℤ) ≤ 6*(loss c*sz w)^3 := by
  have d := val_det h (rot_dvd ht h) (rot_dvd ht (rot_dvd ht h))
  have r := Int.le_of_dvd (abs_pos.mpr (rot_det hc nw)) ((dvd_abs ..).mpr d)
  have z : 0 < loss c := loss_one c
  have s := sz_nonneg w
  have x := sz_nonneg (rot c w)
  apply (r.trans (det_sz _ _ _)).trans
  rw [show 6*(loss c*sz w)^3 =
    6*sz w*(loss c*sz w)*(loss c*(loss c*sz w)) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rot_sz c w) (by positivity))
    ((rot_sz _ _).trans (mul_le_mul_of_nonneg_left (rot_sz c w) z.le))
    (sz_nonneg _) (by positivity)

theorem times_sz (R : Rows) (v : Vec) : sz (times R v) ≤ size R * sz v := by
  apply bound
  intro i
  have a (j : Fin 3) : |v j*R j i| ≤ sz v*sz (R j) := pair _ _ _ _
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (a 2)).trans
  apply (add_le_add (add_le_add (a 0) (a 1)) le_rfl).trans
  unfold size
  linarith [sz_nonneg v]

def gap (c : ℤ) (R : Rows) := 6*(3*loss c*size R)^3

theorem gap_pos (c : ℤ) (R : Rows) : 0 < gap c R := by
  have z : 0 < loss c := loss_one c
  have s := size_pos R
  unfold gap
  positivity

theorem Tracks.sep (e : Tracks R s D q t x) (nr : disc R ≠ 0)
    (hc : ¬∃ z : ℤ, z^3=c) (ht : (q:ℤ) ∣ t^3-c)
    (d : (q:ℤ) ∣ 3*polar v x) (nv : v ≠ 0) :
    (q:ℤ) ≤ gap c R * sz v^3 := by
  have nz : (3:ℤ) • times R v ≠ 0 := smul_ne_zero (by decide) (times_ne nr nv)
  have d' := e.lower d
  rw [show (3:ℕ) • times R v = (3:ℤ) • times R v by ext i;simp] at d'
  apply (val_lower hc ht d' nz).trans
  rw [sc_sz,show |(3:ℤ)|=3 by norm_num,gap,
    show 6*(3*loss c*size R)^3*sz v^3=6*(loss c*(3*(size R*sz v)))^3 by ring]
  have l : (0:ℤ) < loss c := loss_one c
  have s := sz_nonneg (times R v)
  gcongr
  exact times_sz _ _

#print axioms Tracks.sep

end Kit

end ThreeCubesResearch.QC
