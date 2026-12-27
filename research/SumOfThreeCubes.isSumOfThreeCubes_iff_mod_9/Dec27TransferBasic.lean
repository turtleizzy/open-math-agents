import EisensteinResidual
import Dec26LiftNorm

/-! Congruence arithmetic for Eisenstein factors of the split cubic residual. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

def f (C : Eis) := C.re^3+C.im^3
def D (b : ℤ) (A B : Eis) := A^3-(b:Eis)*B^3

theorem f_eq (C : Eis) : f C=(C.re+C.im)*C.norm := by
  rw [f,norm_formula]
  ring

def Rel (m : ℤ) (C T : Eis) :=
  C.re ≡ T.re [ZMOD m] ∧ C.im ≡ T.im [ZMOD m]

variable {m b : ℤ} {A B C T : Eis}

theorem Rel.refl (A : Eis) : Rel m A A := ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩
theorem Rel.symm (h : Rel m A B) : Rel m B A := ⟨h.1.symm,h.2.symm⟩
theorem Rel.trans (h : Rel m A B) (g : Rel m B C) : Rel m A C :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩
theorem Rel.sub (h : Rel m A B) (g : Rel m C T) : Rel m (A-C) (B-T) :=
  ⟨h.1.sub g.1,h.2.sub g.2⟩

theorem Rel.mul (h : Rel m A B) (g : Rel m C T) : Rel m (A*C) (B*T) :=
  ⟨(h.1.mul g.1).add ((h.2.mul_left (-1)).mul g.2),
    ((h.1.mul g.2).add (h.2.mul g.1)).add ((h.2.mul_left (-1)).mul g.2)⟩

theorem Rel.pow (h : Rel m A B) (i : ℕ) : Rel m (A^i) (B^i) := by
  induction i with
  | zero => simp only [pow_zero];exact Rel.refl _
  | succ i ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem Rel.cast {x y : ℤ} (h : x ≡ y [ZMOD m]) : Rel m (x:Eis) (y:Eis) := by
  simpa [Rel] using h

theorem Rel.D (h : Rel m A B) (g : Rel m C T) (b : ℤ) :
    Rel m (D b A C) (D b B T) := (h.pow 3).sub ((Rel.refl (b:Eis)).mul (g.pow 3))

theorem Rel.norm (h : Rel m A B) : A.norm ≡ B.norm [ZMOD m] := by
  rw [norm_formula,norm_formula]
  exact NormLift.form_congr h.1 h.2

theorem Rel.f (h : Rel m A B) : f A ≡ f B [ZMOD m] :=
  (h.1.pow 3).add (h.2.pow 3)

#print axioms f_eq
#print axioms Rel.D
#print axioms Rel.norm

end ThreeCubesResearch.ResidualTransfer
