import CubicGapExceptionalEveryTargetCenter
import CubicGapExceptionalChartForms
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! Local integrality of a projective surface point is open at every
finite prime and invariant under any common nonzero scalar. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalLocalWindows
open Topology Filter CubicPath
variable {K : Type*} [NormedField K]

def Integral (P : Point K) : Prop := P 3≠0 ∧ ∀ i : Fin 3, ‖P i.castSucc/P 3‖≤1

theorem scale_iff (h : K) (hn : h≠0) (P : Point K) :
    Integral (scale h P) ↔ Integral P := by
  simp [Integral,scale,hn,mul_div_mul_left]

theorem isOpen_integral [IsUltrametricDist K] : IsOpen {P : Point K | Integral P} := by
  apply isOpen_iff_mem_nhds.mpr
  intro P hP
  obtain ⟨n,bound⟩ := hP
  have nz : ∀ᶠ Q : Point K in 𝓝 P, Q 3≠0 :=
    (isOpen_ne_fun (continuous_apply 3) continuous_const).mem_nhds n
  have all (i : Fin 3) : ∀ᶠ Q : Point K in 𝓝 P, ‖Q i.castSucc/Q 3‖≤1 := by
    have ho : IsOpen (Metric.closedBall (0:K) 1) := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
    have mem : P i.castSucc/P 3∈Metric.closedBall (0:K) 1 := by simpa [Metric.mem_closedBall] using bound i
    have cont : ContinuousAt (fun Q : Point K => Q i.castSucc/Q 3) P :=
      (continuous_apply _).continuousAt.div (continuous_apply _).continuousAt n
    have hit := cont (ho.mem_nhds mem)
    filter_upwards [hit] with Q hQ
    change Q i.castSucc/Q 3∈Metric.closedBall (0:K) 1 at hQ
    simpa [Metric.mem_closedBall] using hQ
  filter_upwards [nz,eventually_all.mpr all] with Q h₁ h₂
  exact ⟨h₁,h₂⟩

theorem at_prime (p : ℕ) [Fact p.Prime] (P : Point ℤ) (unit : ¬(p:ℤ)∣P 3) :
    Integral (fun i => (P i:ℚ_[p])) := by
  have norm : ‖(P 3:ℚ_[p])‖=1 := by
    have le := Padic.norm_int_le_one (p:=p) (P 3)
    apply le_antisymm le
    exact le_of_not_gt (fun small => unit (Padic.norm_intCast_lt_one_iff.mp small))
  have nz : (P 3:ℚ_[p])≠0 := fun z => by rw [z,norm_zero] at norm; norm_num at norm
  exact ⟨nz,fun i => by simp only [norm_div,norm,div_one]; exact Padic.norm_int_le_one _⟩

theorem chart_open [IsUltrametricDist K] (F : CubicGapCrossedGeometry.Coefficients) :
    IsOpen {V : K×K | Integral (CubicGapCrossedGeometry.chart F V.1 V.2)} := by
  apply isOpen_integral.preimage
  apply continuous_pi
  intro i
  dsimp [CubicGapCrossedGeometry.chart,TangentPencil.atBinary]; fun_prop

#print axioms isOpen_integral
#print axioms at_prime
#print axioms chart_open
end ThreeCubesResearch.CubicGapExceptionalLocalWindows
