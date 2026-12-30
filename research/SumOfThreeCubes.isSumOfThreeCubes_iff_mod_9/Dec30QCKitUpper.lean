import Dec30QCKitTransfer

/-! Reduction of the second-order lift modulo three short polar directions. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {R : Rows} {s c D n t A : ℤ} {x : Vec} {q : ℕ}

theorem cut (p : 0 < q) (e : frame (fun w => (q:ℤ) ∣ polar w x) A) :
    ∃ w, (q:ℤ) ∣ polar w x ∧ sz (x - (q:ℤ) • w) ≤ 3*q*A := by
  obtain ⟨u,v,w,hu,hv,hw,su,sv,sw,ne⟩ := e
  have nz : det ((q:ℤ) • u) ((q:ℤ) • v) ((q:ℤ) • w) ≠ 0 := by
    rw [det_scale]
    exact mul_ne_zero (by positivity) ne
  have sm {u : Vec} (s : sz u ≤ A) : sz ((q:ℤ) • u) ≤ q*A := by
    rw [sc_sz,abs_of_nonneg (by positivity : (0:ℤ) ≤ q)]
    exact mul_le_mul_of_nonneg_left s (by positivity)
  obtain ⟨i,j,k,t⟩ := FX.Mesh.reduce _ _ _ nz (sm su) (sm sv) (sm sw) x
  refine ⟨i • u + j • v + k • w,?_,?_⟩
  · rw [show polar (i • u + j • v + k • w) x =
      i*polar u x + j*polar v x + k*polar w x by simp [polar];ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _))
      (dvd_mul_of_dvd_right hw _)
  rw [mul_assoc,smul_add,smul_add,smul_comm (q:ℤ) i,smul_comm (q:ℤ) j,smul_comm (q:ℤ) k]
  exact t

def cost (s c : ℤ) (R : Rows) := 8*(3*stretch s c R)^3

theorem cost_pos (ns : s ≠ 0) (c : ℤ) (R : Rows) : 0 < cost s c R := by
  have z := size_pos R
  have l : 0 < loss c := loss_one c
  unfold cost stretch
  positivity

theorem Tracks.small (e : Tracks R s D q t x) (unit : IsCoprime (q:ℤ) D)
    (nr : disc R ≠ 0) (ns : s ≠ 0) (hc : ¬∃ z : ℤ, z^3=c)
    (hq : 0 < q) (ht : (q:ℤ) ∣ t^3-c) (hit : (q:ℤ)^2 ∣ cube x-n) :
    ∃ T, congr q T x ∧ (q:ℤ)^2 ∣ cube T-n ∧ sz T^3 ≤ cost s c R*(q:ℤ)^4 := by
  obtain ⟨L,lp,lo,hi⟩ := cube_root q (by exact_mod_cast hq)
  obtain ⟨w,tw,sw⟩ := cut hq (e.frame unit nr ns hc hq ht lp lo)
  refine ⟨x-(q:ℤ) • w,?_,?_,?_⟩
  · intro i
    simp
  · rw [sub_eq_add_neg x,←smul_neg]
    apply (hit_move hq hit _).mpr
    rw [show polar (-w) x= -(polar w x) by simp [polar];ring]
    exact dvd_mul_of_dvd_right (dvd_neg.mpr tw) _
  · have l := pow_le_pow_left₀ (sz_nonneg _) sw 3
    have z := mul_le_mul_of_nonneg_left hi
      (show (0:ℤ) ≤ (3*stretch s c R)^3*(q:ℤ)^3 by unfold stretch;positivity)
    unfold cost
    linarith

#print axioms Tracks.small

end Kit

end ThreeCubesResearch.QC
