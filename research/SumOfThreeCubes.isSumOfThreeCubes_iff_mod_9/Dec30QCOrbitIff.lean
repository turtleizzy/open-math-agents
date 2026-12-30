import Dec30QCOrbitSim
import Dec26GridCriterion
import Dec29FXUnitaryEis

/-! Each integral representation admits an integral unitary similitude with a single bounded multiplier. -/
namespace ThreeCubesResearch.QC

namespace Sim
open NormGrid FX.Unitary Matrix EisensteinResidual

def rotated (d : Vec Eis) : Vec Eis := ⟨d.r,star W*d.s,W*d.t⟩

theorem rotation (n x : ℤ) (d : Vec Eis) :
    ev (W*x) (rotated d) = ev (x:Eis) d ∧
    N (n:Eis) (rotated d) = N (n:Eis) d := by
  have a := omega_cube Wtrace Wnorm
  have b := omega_cube (w := star W) (z := W) (by rw [add_comm]; exact Wtrace)
    (by rw [_root_.mul_comm]; exact Wnorm)
  simp only [ev,N,rotated]
  constructor
  · linear_combination (x:Eis)*d.s*Wnorm + (x:Eis)^2*d.t*a
  · linear_combination (n:Eis)*d.s^3*b + (n:Eis)^2*d.t^3*a -
      3*(n:Eis)*d.r*d.s*d.t*Wnorm

def HasOrbit (n x y z : ℤ) : Prop :=
  ∃ (q : Eis) (T : Mat Eis), q ≠ 0 ∧ q.norm ≤ twistBound n ∧
    T * X (n:Eis) = target x y z * T ∧
    Tᴴ * FX.Unitary.J * T = (q*star q) • FX.Unitary.J ∧ T.det = q*star q*q

theorem lift {n x y z : ℤ} (hn : ¬ ∃ c : ℤ, c^3=n) (eq : x^3+y^3+z^3=n) :
    HasOrbit n x y z := by
  let b := beta y z
  have h : b.re^3+b.im^3+x^3=n := by
    change y^3+z^3+x^3=n
    linear_combination eq
  have hb : b ≠ 0 := by
    intro he
    rw [he] at h
    exact hn ⟨x,by simpa using h⟩
  obtain ⟨q,_,B,_,_,H,hq,_,_,_,_,_,_,_,hd⟩ := short_lift hn h
  have he : (x:Eis)^3+(y+z:Eis)*b*star b=n := by
    unfold b
    rw [_root_.mul_assoc,beta_norm,←Int.cast_pow,←Int.cast_add,←Int.cast_mul,
      ←Int.cast_add,marked]
    congr 1
    linear_combination eq
  have hr := rotation n x B
  obtain ⟨T,hT⟩ := similitude Wtrace Wnorm (star_intCast n) (star_intCast x)
    he (hr.2.trans H.col) hb (hr.1.symm ▸ hd)
  exact ⟨q,T,H.nonzero,hq,hT⟩

theorem recover {n x y z : ℤ} (h : HasOrbit n x y z) : x^3+y^3+z^3=n := by
  obtain ⟨q,T,hq,_,he,_,hd⟩ := h
  have hu : T.det ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero hq (star_ne_zero.mpr hq)) hq
  have hc : (X (n:Eis)).det=n := by simp [X,det_fin_three]
  have hv := congrArg Matrix.det he
  rw [det_mul,det_mul,hc,det_target,_root_.mul_comm T.det] at hv
  exact Int.cast_injective (α:=Eis) (mul_right_cancel₀ hu hv.symm)

theorem ordered_iff {n : ℤ} (hn : ¬ ∃ c : ℤ, c^3=n) (x y z : ℤ) :
    x^3+y^3+z^3=n ↔ HasOrbit n x y z := ⟨lift hn,recover⟩

#print axioms rotation
#print axioms lift
#print axioms recover
#print axioms ordered_iff

end Sim

end ThreeCubesResearch.QC
