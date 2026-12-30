import Dec30QCKitMap

/-! Transfer between a pure cubic congruence and squares of the three coordinates. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

def Tracks (R : Rows) (s D : ℤ) (q : ℕ) (t : ℤ) (x : Vec) :=
  ∀ i, (q:ℤ) ∣ val (R i) t - (s*D)^2*x i^2

def stretch (s c : ℤ) (R : Rows) := s^2 * (6*size R^2) * loss c^2

variable {R : Rows} {s c D t L : ℤ} {x : Vec} {q : ℕ}

theorem Tracks.pair (e : Tracks R s D q t x) (w : Vec) :
    (q:ℤ) ∣ val (times R w) t - (s*D)^2 * polar w x := by
  rw [show val (times R w) t - (s*D)^2 * polar w x =
    w 0*(val (R 0) t - (s*D)^2*x 0^2) + w 1*(val (R 1) t - (s*D)^2*x 1^2) +
    w 2*(val (R 2) t - (s*D)^2*x 2^2) by simp [val,times,polar];ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (e 0) _) (dvd_mul_of_dvd_right (e 1) _))
    (dvd_mul_of_dvd_right (e 2) _)

theorem Tracks.move (e : Tracks R s D q t x) (unit : IsCoprime (q:ℤ) D)
    {w : Vec} (h : (q:ℤ) ∣ val w t) : (q:ℤ) ∣ polar (s^2 • adj R w) x := by
  have a := e.pair (adj R w)
  rw [times_adj,show val (disc R • w) t = disc R * val w t by simp [val];ring,
    show (s*D)^2 * polar (adj R w) x = D^2*polar (s^2 • adj R w) x by simp [polar];ring] at a
  exact (show IsCoprime (q:ℤ) (D^2) from unit.pow_right).dvd_of_dvd_mul_left
    ((dvd_sub_right (dvd_mul_of_dvd_right h _)).mp a)

theorem Tracks.frame (e : Tracks R s D q t x) (unit : IsCoprime (q:ℤ) D)
    (nr : disc R ≠ 0) (ns : s ≠ 0) (hc : ¬∃ z : ℤ, z^3=c)
    (hq : 0 < q) (ht : (q:ℤ) ∣ t^3-c) (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) :
    FX.Mesh.frame (fun w => (q:ℤ) ∣ polar w x) (stretch s c R * L) := by
  obtain ⟨u,v,w,hu,hv,hw,su,sv,sw,nw⟩ := val_frame hc hq ht lp lo
  have small {z : Vec} (l : sz z ≤ loss c^2 * L) :
      sz (s^2 • adj R z) ≤ stretch s c R * L := by
    rw [sc_sz,abs_of_nonneg (sq_nonneg _),stretch,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((adj_sz _ _).trans
      (mul_le_mul_of_nonneg_left l (by positivity))) (sq_nonneg _)
  refine ⟨_,_,_,e.move unit hu,e.move unit hv,e.move unit hw,small su,small sv,small sw,?_⟩
  rw [det_scale]
  exact mul_ne_zero (by positivity) (det_adj_ne nr nw)

theorem Tracks.lower (e : Tracks R s D q t x) {v : Vec}
    (d : (q:ℤ) ∣ 3*polar v x) : (q:ℤ) ∣ val (3 • times R v) t := by
  rw [show val (3 • times R v) t =
    3*(val (times R v) t - (s*D)^2 * polar v x) + (s*D)^2*(3*polar v x) by simp [val];ring]
  exact dvd_add (dvd_mul_of_dvd_right (e.pair v) _) (dvd_mul_of_dvd_right d _)

#print axioms Tracks.frame
#print axioms Tracks.lower

end Kit

end ThreeCubesResearch.QC
