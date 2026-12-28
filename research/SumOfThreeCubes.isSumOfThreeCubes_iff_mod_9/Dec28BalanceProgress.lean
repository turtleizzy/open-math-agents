import Dec28BalanceRoot
import Dec26LiftNorm

/-! An integral arithmetic progression for any compatible norm factor. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D M w : ℤ} {U : Vec ℤ} {T : Eis}

def Progression (n C D M w : ℤ) (U : Vec ℤ) (T : Eis) : Prop :=
  ∃ a b : ℤ, 0<a ∧ ∀ i : ℕ,
    ∃ Y d : ℤ, ∃ V : Eis, Row n C D (a*i+b) Y d T V U ∧
      C ≡ D*Y [ZMOD M] ∧ w ≡ D^3*d [ZMOD M] ∧ Rel M 1 V

theorem progression (h : Data n C D U)
    (dw : W n C D=T.norm*w) (p : 0<T.norm)
    (pm : 0<M) (cp : IsCoprime D M) :
    Progression n C D M w U T := by
  let j := A n C D ^ 2*T.norm*M
  have cj := (h.coprime_A.pow_right (n:=2)).mul_right
    (h.coprime_W.of_isCoprime_of_dvd_right (show T.norm∣W n C D from ⟨w,dw⟩))
  obtain ⟨z,dz⟩ := h.root
  obtain ⟨b,eh,eb⟩ := NormLift.crt (cj.mul_right cp) z 0
  refine ⟨D*j,b,mul_pos h.dpos (mul_pos (mul_pos (sq_pos_of_ne_zero h.anonzero) p) pm),?_⟩
  intro i
  have dr : j∣D*j*i+b := dvd_add (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    (eb.dvd_iff.mp (dvd_zero _))
  have ev : z ≡ D*j*i+b [ZMOD D] := eh.trans (by
    rw [Int.modEq_iff_dvd,add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  exact h.specialize dw dr ((((ev.pow 2).mul_left 3).add_left C).dvd_iff.mp dz)

#print axioms progression

end ThreeCubesResearch.CubicBalance
