import Dec30QCProjFactor
import Dec26GridCriterion

/-! The two products, one norm and an integer scalar controlling a family of ternary cubics. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


def form (k r y z : ℤ) : ℤ :=
  r^3+y^3+z^3-3*k*(y+z)*(beta r z).norm

def gain (c : ℤ) (q : Eis) : Eis := 3*W*c*q^2

def offset (k c r z s : ℤ) : Eis :=
  beta (c*(1-k)*r) (s-c*z-k*c*(r-z))

def error (n k c r z s : ℤ) : ℤ :=
  (c*r)^3+(s-c*z)^3+(c*z)^3-3*k*s*c^2*(beta r z).norm-c^3*n

structure Factors (n c : ℤ) (q : Eis) (r z : ℤ) (A B : Vec ℤ) (E H : Vec Eis) : Prop where
  base : mul n A B=sc c (thetaSub r)
  mix : mul (n:Eis) E H=sc (W*q) (Proj.rotated n A B)
  col : N (n:Eis) E=q*beta r z

def test (n k c : ℤ) (q : Eis) (r : ℤ) (H : Vec Eis) : ℤ :=
  (star (gain c q)*N (n:Eis) H).re - (gain c q).norm*(c*(1-k)*r)

structure Packet (n k c : ℤ) (q : Eis) (r z : ℤ) (A B : Vec ℤ) (E H : Vec Eis) : Prop
    extends Factors n c q r z A B E H where
  first : 1 ≤ c ∧ c ≤ 6*|n|
  second : q ≠ 0 ∧ q.norm ≤ twistBound n
  ne : r ≠ 0
  match_eq : test n k c q r H=0

theorem change (n k c r : ℤ) (q : Eis) (H : Vec Eis) :
    test n k c q r H=test n 0 c q r H+k*c*(gain c q).norm*r := by
  unfold test
  ring

theorem nodal (t s y : ℤ) :
    form 1 (t+s) y (s-y) = t^3-s^3-3*t*s*y := by
  simp only [form,norm_formula,beta]
  ring

theorem error_eq (n k c r y z : ℤ) :
    error n k c r z (c*(y+z))=c^3*(form k r y z-n) := by
  unfold form error
  ring

#print axioms change
#print axioms nodal
#print axioms error_eq

end Piv

end ThreeCubesResearch.QC
