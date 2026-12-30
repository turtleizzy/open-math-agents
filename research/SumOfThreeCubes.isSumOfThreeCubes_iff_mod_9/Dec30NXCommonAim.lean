import Dec30NXCommonRoot

/-! The pair-sum condition is a binary quadratic in an Eisenstein numerator of norm one after division by its conjugate. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

def Aim (m : ℤ) (B : Eis) (h : ℤ) (R : Eis) : Prop :=
  h*R.norm ≡ mark (B*star R^2) [ZMOD m]

def aa (B : Eis) (h : ℤ) := B.re-2*B.im-h
def jj (B : Eis) (h : ℤ) := -4*B.re+2*B.im+h
def cc (B : Eis) (h : ℤ) := B.re+B.im-h

theorem angular (m : ℤ) (B : Eis) (h r s : ℤ) :
    Aim m B h ⟨r,s⟩ ↔ m∣aa B h*s^2+jj B h*r*s+cc B h*r^2 := by
  rw [Aim,Int.modEq_iff_dvd]
  apply iff_of_eq
  congr 1
  simp [aa,jj,cc,mark,norm_formula,re_mul,im_mul,sq]
  ring

theorem discriminant (B : Eis) (h : ℤ) :
    jj B h^2-4*aa B h*cc B h = 3*(4*B.norm-h^2) := by
  rw [aa,jj,cc,norm_formula]
  ring

variable {p : ℕ} [hp : Fact p.Prime] {B : Eis} {h : ℤ}

theorem excludes (v : ¬EqE p 0 B) (w : (3:ZMod p)≠0) :
    ¬(((jj B h:ℤ):ZMod p)+aa B h=0 ∧ ((cc B h:ℤ):ZMod p)-aa B h=0) := by
  rintro ⟨a,b⟩
  unfold aa jj cc at *
  push_cast at a b
  apply v
  constructor
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [re_zero,Int.cast_zero]
    apply Eq.symm
    apply mul_left_cancel₀ w
    linear_combination -a
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  rw [im_zero,Int.cast_zero]
  apply Eq.symm
  apply mul_left_cancel₀ w
  linear_combination b

#print axioms angular
#print axioms excludes

end Common

end ThreeCubesResearch.NX
