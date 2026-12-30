import Dec30QCReturnRatio

/-! Along a rational chord in the tangent plane the second tangent contracts onto the quartic normal. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

structure Chord (n D E z : ℤ) (A P v : Vec) : Prop where
  first : cube A=n*D^3
  second : cube P=n*E^3
  tangent : polar v A=0
  along : D • P=E • A+z • v
  dn : D ≠ 0
  en : E ≠ 0
  zn : z ≠ 0

theorem Chord.step (h : Chord n D E z A P v) : z*cube v= -3*E*polar A v := by
  have k : cube (E • A+z • v)=E^3*cube A := by
    rw [← h.along,Stride.cube_scale,h.first,h.second]
    ring
  rw [← Stride.cube_scale,← sub_eq_zero,FX.Mesh.taylor,Stride.polar_scale,
    show polar (E • A) v=E*polar A v by simp [polar];ring,h.tangent] at k
  apply mul_left_cancel₀ (pow_ne_zero 2 h.zn)
  linear_combination k

theorem Chord.off (h : Chord n D E z A P v) (e : ∀ i, Block.coeff A i ≠ 0)
    (p : v ≠ 0) : polar A v ≠ 0 := by
  intro f
  have z := h.step
  rw [f,mul_zero] at z
  have r := (mul_eq_zero.mp z).resolve_left h.zn
  obtain ⟨i,b⟩ := exists_coord p
  have d : (↑(0:ℕ):ℤ) ∣ (1:ℤ)*Block.coeff A i*v i^5 :=
    Block.coordinate (by simp [h.tangent]) (by simp [f]) (by simp [r]) i
  exact mul_ne_zero (e i) (pow_ne_zero 5 b) (by simpa using d)

theorem Chord.perp (h : Chord n D E z A P v) (a : polar W A=0) (b : polar W P=0) :
    dot W (term A v)=0 := by
  have k : polar W (E • A+z • v)=0 := by rw [← h.along,Stride.polar_scale,b,mul_zero]
  have y : E*z*dot W (term A v)=
      cube v*(polar W (E • A+z • v)-E^2*polar W A)-
      z*polar W v*(z*cube v+3*E*polar A v) := by
    simp only [dot,term,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply mul_left_cancel₀ (mul_ne_zero h.en h.zn)
  rw [y,a,k,h.step]
  ring

#print axioms Chord.step
#print axioms Chord.off
#print axioms Chord.perp

end
end Return

end ThreeCubesResearch.QC
