import Dec28EBGridSound
import Dec26GridQuadratic
import CubicPath

/-! Simultaneous cubic norms on the homogeneous surface. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

def H (P : Point ℤ) : Vec ℤ := ⟨-P 2,P 3,0⟩
def C (P : Point ℤ) : Eis := ⟨P 0,P 1⟩
def S (P : Point ℤ) : ℤ := P 0+P 1
def F (n : ℤ) (P : Point ℤ) : ℤ := P 0^3+P 1^3+P 2^3-n*P 3^3

/-- The homogeneous form of the fixed scalar lift. A common
multiplier of x,y,z,d is included in P itself. -/
structure Project (n : ℤ) (A : Vec ℤ) (B : Vec Eis) (P : Point ℤ) : Prop where
  row : mul n A (factor n B) = H P
  col : N (n:Eis) B = C P
  balance : N n A = S P

variable {n : ℤ} {A : Vec ℤ} {B : Vec Eis} {P : Point ℤ}

theorem H_norm (n : ℤ) (P : Point ℤ) : N n (H P) = n*P 3^3 - P 2^3 := by
  simp only [N,H]
  ring

theorem Project.nH (h : Project n A B P) : N n (H P) = S P * (C P).norm := by
  rw [←h.row,NormGrid.norm_mul,h.balance]
  change S P * N n (NormGrid.R n B) = _
  rw [norm_R,h.col]

theorem Project.sound (h : Project n A B P) : On n P := by
  have g := h.nH
  rw [H_norm,norm_formula] at g
  simp only [C,S] at g
  unfold On
  linear_combination -g

theorem Project.zero (h : Project n A B P) : F n P=0 := sub_eq_zero.mpr h.sound

theorem C_ne (u : S P ≠ 0) : C P ≠ 0 := by
  intro h
  exact u (show (C P).re+(C P).im=0 by rw [h];rfl)

theorem Project.regular (h : Project n A B P) (u : S P ≠ 0) :
    N n (H P) ≠ 0 := by
  rw [h.nH]
  exact mul_ne_zero u (norm_pos (C_ne u)).ne'

theorem project_iff {m x y z : ℤ} :
    Project n A B ![m*x,m*y,m*z,m] ↔ Lift n m A B x y z := by
  have cn : (n:Eis)=put n := by ext <;> simp [put]
  have r : H ![m*x,m*y,m*z,m]=sc m (thetaSub z) := by
    apply Vec.ext <;> simp [H,sc,thetaSub]
  have s : S ![m*x,m*y,m*z,m]=m*(x+y) := by simp [S,mul_add]
  constructor
  · intro h
    exact ⟨h.row.trans r,cn ▸ h.col,h.balance.trans s⟩
  intro h
  exact ⟨h.row.trans r.symm,by rw [cn];exact h.col,h.balance.trans s.symm⟩

#print axioms Project.sound
#print axioms project_iff

end ThreeCubesResearch.FixedGrid
