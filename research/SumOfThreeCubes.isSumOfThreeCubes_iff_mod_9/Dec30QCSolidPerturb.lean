import Dec30QCSolidDivide
import Dec30QCSolidShift

/-! Polarizing the cubic norm preserves the entire congruence modulus after division by the evaluation target. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open NormGrid
variable {n x β q : Eis} {B C : Vec Eis} {m : ℤ}

theorem move_eval (t : ℤ) (hB : β ∣ ev x B) (hC : β ∣ ev x C) :
    β ∣ ev x (shift B t C) := by
  rw [show ev x (shift B t C)=ev x B+(t:Eis)*ev x C by simp only [ev,shift]; ring]
  exact dvd_add hB (dvd_mul_of_dvd_right hC _)

theorem polar (n : Eis) (B C : Vec Eis) (m : ℤ) :
    N n (shift B m C)=N n B+3*(m:Eis)*(mul n C (adj n B)).r+
      3*(m:Eis)^2*(mul n B (adj n C)).r+(m:Eis)^3*N n C := by
  simp only [N,shift,mul,adj]
  ring

theorem perturb (m : ℤ) (hz : β ∣ n-x^3)
    (hB : β ∣ ev x B) (hC : β ∣ ev x C) (he : N n B=q*β) :
    ∃ u : Eis, N n (shift B m C)=(q+(m:Eis)*u)*β := by
  obtain ⟨A,hA⟩ := between hz hB hC
  obtain ⟨D,hD⟩ := between hz hC hB
  obtain ⟨w,hw⟩ := divides_norm hz hC
  refine ⟨3*A.r+3*(m:Eis)*D.r+(m:Eis)^2*w,?_⟩
  rw [polar,hA,hD,he,hw]
  simp only [sc]
  ring

theorem retain (h : Avoid m q.norm) (u : Eis) :
    Avoid m (q+(m:Eis)*u).norm := by
  intro p hp pd
  apply avoid_mod _ (h p hp pd)
  obtain ⟨a,rfl⟩ := pd
  rw [map_add,map_mul,map_intCast]
  have t : (((p:ℤ)*a:ℤ):E p)=0 := by
    apply QuadraticAlgebra.ext <;> simp
  rw [t,zero_mul,add_zero]

theorem retain_shape {k : ℤ} (h : Shape B k) (hm : 3 ∣ m) (C : Vec Eis) :
    Shape (shift B m C) k := by
  have h₁ : (m:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hm
  have h₂ : (m:E 3)=0 := by apply QuadraticAlgebra.ext <;> simp [h₁]
  constructor <;> simp [shift,h.r,h.s,h.t,h₂]

#print axioms perturb
#print axioms retain
#print axioms retain_shape

end Flag.Solid

end ThreeCubesResearch.QC
