import Dec28FractionPrescribe
import Mathlib.Tactic.ComputeDegree

/-! A monic sextic tests the norm of a difference with one free coefficient. -/
namespace ThreeCubesResearch.CubicBalance

open EisensteinResidual QuadraticAlgebra ResidualTransfer Polynomial

noncomputable def diskPoly (n y : ℤ) (B : Eis) (p : ℕ) : (ZMod p)[X] :=
  let r : (ZMod p)[X] := X^3-C (3*(y:ZMod p)^2)*X+C (uConst n B y : ZMod p)
  let s : (ZMod p)[X] := C (3*(y:ZMod p))*X^2-C (3*(y:ZMod p)^2)*X-C (vConst n B : ZMod p)
  r^2-r*s+s^2

theorem disk_degree (n y : ℤ) (B : Eis) (p : ℕ) : (diskPoly n y B p).natDegree≤6 := by
  simp only [diskPoly]
  compute_degree!

theorem disk_eval (n x y : ℤ) (B : Eis) (p : ℕ) :
    (diskPoly n y B p).eval (x:ZMod p)=0 ↔ (p:ℤ) ∣ (D n ⟨x,y⟩ B).norm := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,norm_formula,real_D,imag_D]
  simp only [diskPoly,eval_pow,eval_sub,eval_mul,eval_C,eval_X,eval_add]
  push_cast
  rfl

theorem disk_ne {p : ℕ} (hp : p.Prime) (h : 6<p) (n y : ℤ) (B : Eis) :
    diskPoly n y B p ≠ 0 := by
  obtain ⟨x,hx⟩ := ResidualTransfer.avoid hp h n y B
  intro e
  exact hx ((disk_eval ..).mp (by rw [e,eval_zero]))

#print axioms disk_degree
#print axioms disk_eval
#print axioms disk_ne

end ThreeCubesResearch.CubicBalance
