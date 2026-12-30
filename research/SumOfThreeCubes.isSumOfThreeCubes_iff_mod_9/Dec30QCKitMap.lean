import Dec30QCKitNorm

/-! Transferring the frame along the integral adjugate of a fixed matrix. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

abbrev Rows := Fin 3 → Vec

def disc (R : Rows) : ℤ := det (R 0) (R 1) (R 2)

def times (R : Rows) (w : Vec) : Vec :=
  fun i => w 0*R 0 i + w 1*R 1 i + w 2*R 2 i

def adj (R : Rows) (w : Vec) : Vec :=
  ![det w (R 1) (R 2), det (R 0) w (R 2), det (R 0) (R 1) w]

def size (R : Rows) : ℤ := sz (R 0) + sz (R 1) + sz (R 2) + 1

theorem size_pos (R : Rows) : 0 < size R := by
  unfold size
  linarith [sz_nonneg (R 0),sz_nonneg (R 1),sz_nonneg (R 2)]

theorem row_sz (R : Rows) (i : Fin 3) : sz (R i) ≤ size R := by
  have e : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases e i with rfl|rfl|rfl <;> unfold size <;>
    linarith [sz_nonneg (R 0),sz_nonneg (R 1),sz_nonneg (R 2)]

theorem adj_sz (R : Rows) (w : Vec) : sz (adj R w) ≤ 6*size R^2 * sz w := by
  have z (i : Fin 3) := sz_nonneg (R i)
  have s := sz_nonneg w
  have p := size_pos R
  apply bound
  intro i
  fin_cases i
  · apply (det_sz w (R 1) (R 2)).trans
    rw [show 6*size R^2*sz w=6*sz w*size R*size R by ring]
    gcongr <;> first | apply row_sz | apply z
  · apply (det_sz (R 0) w (R 2)).trans
    rw [show 6*size R^2*sz w=6*size R*sz w*size R by ring]
    gcongr <;> first | apply row_sz | apply z
  · apply (det_sz (R 0) (R 1) w).trans
    rw [show 6*size R^2*sz w=6*size R*size R*sz w by ring]
    gcongr <;> first | apply row_sz | apply z

theorem times_adj (R : Rows) (w : Vec) : times R (adj R w) = disc R • w := by
  ext i
  exact (cramer (R 0) (R 1) (R 2) w i).symm

theorem disc_matrix (R : Rows) : disc R = (Matrix.of R).det := by
  simp [disc,det,cross,dot,Matrix.det_fin_three];ring

theorem det_times (R : Rows) (u v w : Vec) :
    det (times R u) (times R v) (times R w) = det u v w * disc R := by
  let M : Rows := ![u,v,w]
  let T : Rows := ![times R u,times R v,times R w]
  change disc T = disc M * disc R
  rw [disc_matrix,disc_matrix,disc_matrix,←Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i <;> simp [T,M,times,Matrix.mul_apply,Fin.sum_univ_three]

theorem det_adj_ne {R : Rows} {u v w : Vec} (nr : disc R ≠ 0) (h : det u v w ≠ 0) :
    det (adj R u) (adj R v) (adj R w) ≠ 0 := by
  intro e
  have t := det_times R (adj R u) (adj R v) (adj R w)
  rw [times_adj,times_adj,times_adj,det_scale,e,zero_mul] at t
  exact mul_ne_zero (pow_ne_zero 3 nr) h t

theorem times_ne {R : Rows} {v : Vec} (nr : disc R ≠ 0) (h : v ≠ 0) :
    times R v ≠ 0 := by
  intro e
  have l : adj R (times R v) = disc R • v := by
    ext i
    fin_cases i <;> simp [adj,disc,times,det,dot,cross] <;> ring
  obtain ⟨i,hi⟩ := exists_coord h
  apply mul_ne_zero nr hi
  rw [←smul_eq_mul,←Pi.smul_apply,←l,e]
  fin_cases i <;> simp [adj,det,dot,cross]

#print axioms det_adj_ne
#print axioms times_ne

end Kit

end ThreeCubesResearch.QC
