import Dec30QCProjMap

/-! Twelve homogeneous quadrics on twenty-one integer coordinates. -/
namespace ThreeCubesResearch.QC

namespace Proj

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

structure Data where
  A : Vec ℤ
  D : Vec ℤ
  V : Vec ℤ
  E : Vec Eis
  H : Vec Eis

def row (n : ℤ) (j : Data) := mul n j.D (R n j.E)
def mark (n : ℤ) (j : Data) := (row n j).s
def column (n : ℤ) (q : Eis) (j : Data) := star q*N (n:Eis) j.E

structure Quad (n c : ℤ) (q : Eis) (j : Data) : Prop where
  av : mul n j.A j.V=sc c (realArm n q.norm j.D j.E)
  ah : sc (star q) (mul (n:Eis) (turn j.A) j.H)=
    sc (c:Eis) (rightArm n q j.D j.E)
  proj : read n (delta
    (sc (q.norm:Eis) (sc (star q) (mul (n:Eis) j.E j.H)))
    (sc (((q.norm^2:ℤ):Eis)) (sc (W-1) (adj (n:Eis) (turn j.A)))))=
    read n (turn (mul n j.D j.V))

variable {n c : ℤ} {q : Eis} {j : Data}

theorem real (h : Quad n c q j) :
    mul n j.A (mul n j.D j.V)=
      sc c (delta (scalar (N n j.D)) (sc q.norm (row n j))) := by
  rw [swap,h.av,sc_mul,squash]
  rfl

theorem eis (h : Quad n c q j) :
    mul (n:Eis) (turn j.A) (sc (star q) (mul (n:Eis) j.E j.H))=
      sc (c:Eis) (delta (scalar (column n q j)) (sc W (liftE (row n j)))) := by
  rw [sc_mul,swap,←sc_mul (n:Eis) (star q) j.E,h.ah,sc_mul,squash_right]
  rfl

theorem project (h : Quad n c q j) :
    delta
      (sc q.norm (sc c (delta (read n (scalar (column n q j)))
        (read n (sc W (liftE (row n j)))))))
      (sc (q.norm^2) (read n (sc (W-1) (scalar ((N n j.A:ℤ):Eis)))))=
    read n (turn (sc c (delta (scalar (N n j.D)) (sc q.norm (row n j))))) := by
  have g := congrArg (mul n j.A) h.proj
  rw [←read_mul,←read_mul,←turn_mul,real h,mul_delta,sc_mul,eis h,sc_mul,sc_mul,
    mul_adj',norm_turn,read_delta,read_sc,read_sc,read_delta,read_sc] at g
  exact g

#print axioms project

end Proj

end ThreeCubesResearch.QC
