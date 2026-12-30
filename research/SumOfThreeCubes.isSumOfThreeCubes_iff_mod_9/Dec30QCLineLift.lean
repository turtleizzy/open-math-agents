import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.GCD

/-! A pair of linear equations on a signed triple and a constrained Hesse incidence. -/
namespace ThreeCubesResearch.QC

namespace Line

def P (M N S : ℤ) := N^3-9*M^3*S

structure Frame (M N R S : ℤ) : Prop where
  size : R^2-R*S+S^2=N^3
  nz : N ≠ 0
  cop : IsCoprime N (3*M*S)

structure Row (M N R S x y z : ℤ) : Prop where
  fst : (R-S)*y+S*z=1+3*M^3*(y+z)
  snd : -S*y+R*z=1+3*M*N*x+6*M^3*(y+z)

structure Test (M N R S n L e : ℤ) : Prop where
  mark : P M N S*e=2*R-S+3*M*(R-2*S)*L
  level : N^3*n=L^3+e*(1+3*M*L)

variable {M N R S x y z n L e : ℤ}

theorem norm {u v : ℤ} (hf : Frame M N R S)
    (h : (R-S)*y+S*z=u) (k : -S*y+R*z=v) :
    N^3*(y^2-y*z+z^2)=u^2-u*v+v^2 := by
  rw [←hf.size,←h,←k]
  ring

theorem lift (hf : Frame M N R S) (hr : Row M N R S x y z) :
    Test M N R S (x^3+y^3+z^3) (N*x+3*M^2*(y+z)) (y+z) := by
  constructor
  · unfold P
    rw [←hf.size]
    linear_combination (R+S)*hr.fst + (R-2*S)*hr.snd
  · linear_combination (y+z)*norm hf hr.fst hr.snd

theorem divisor (h : Test M N R S n L e) (hx : L=N*x+3*M^2*e) :
    1+27*(M*N)^3*n=(1+3*M*L)*((1+3*M*L)^2-9*M*N*x) := by
  subst L
  linear_combination 27*M^3*h.level

theorem hesse (h : Test M N R S n L e) (hx : L=N*x+3*M^2*e) :
    (1+3*M*L)^3+(-1)^3+3*x*(1+3*M*L)*(-1)*(3*M*N)=n*(3*M*N)^3 := by
  linear_combination -divisor h hx

#print axioms norm
#print axioms lift
#print axioms divisor
#print axioms hesse

end Line

end ThreeCubesResearch.QC
