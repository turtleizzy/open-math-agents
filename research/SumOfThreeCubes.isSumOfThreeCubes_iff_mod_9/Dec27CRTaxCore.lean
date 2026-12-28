import CubicGapPell

/-! Four-cube points on tangent planes to the projective Fermat cubic.
The level changes linearly under translation in the tangent direction. -/
namespace ThreeCubesResearch.CubicReturn.Taxicab

structure Row where
  x : ℤ
  y : ℤ
  z : ℤ
  t : ℤ

def tr (A B C : Row) : ℤ :=
  A.x*B.x*C.x+A.y*B.y*C.y+A.z*B.z*C.z+A.t*B.t*C.t

def G (A : Row) : ℤ := A.x^3+A.y^3+A.z^3+A.t^3

def comb (r s : ℤ) (V U : Row) : Row :=
  ⟨r*V.x+s*U.x,r*V.y+s*U.y,r*V.z+s*U.z,r*V.t+s*U.t⟩

theorem cubic (r s : ℤ) (V U : Row) :
    G (comb r s V U)=r^3*G V+3*r^2*s*tr V V U+3*r*s^2*tr V U U+s^3*G U := by
  unfold G comb tr
  dsimp
  ring

theorem linear (W V U : Row) (r s : ℤ) :
    tr W W (comb r s V U)=r*tr W W V+s*tr W W U := by
  unfold tr comb
  dsimp
  ring

theorem quadratic (W V U : Row) (r s : ℤ) :
    tr W (comb r s V U) (comb r s V U)=
    r^2*tr W V V+2*r*s*tr W V U+s^2*tr W U U := by
  unfold tr comb
  dsimp
  ring

/-- The fourth entry of the vector is the negative of the modulus base. -/
def Short (H : ℤ) (A : Row) : Prop :=
  H < -A.t ∧ 0 < -A.t ∧ -A.t < 160*(-A.z) ∧
  -A.z < A.x ∧ A.x < A.y ∧ 12*A.y < 11*(-A.t)

instance (H : ℤ) (A : Row) : Decidable (Short H A) := by
  unfold Short
  infer_instance

structure Seed where
  W : Row
  V : Row
  U : Row
  D : ℤ
  B : ℤ
  root : ℤ

namespace Seed
variable (q : Seed)

/-- After reducing by the Pell norm, the leading part of
`-B G(r V+s U)` is `(a r+b s) s²`. -/
def a : ℤ := -q.B*(q.D*G q.V+3*tr q.V q.U q.U)
def b : ℤ := -q.B*(3*q.D*tr q.V q.V q.U+G q.U)
def c : ℤ := -q.B*G q.V
def d : ℤ := -3*q.B*tr q.V q.V q.U

def Dominates : Prop :=
  (0<q.a ∧ q.b^2≤q.a^2*q.D) ∨ (0<q.b ∧ q.a^2*q.D<q.b^2)

instance : Decidable q.Dominates := by
  unfold Dominates
  infer_instance

structure OK : Prop where
  start : Short 0 q.W
  norm : G q.W=0
  v : tr q.W q.W q.V=0
  u : tr q.W q.W q.U=0
  vv : tr q.W q.V q.V=q.B
  vu : tr q.W q.V q.U=0
  uu : tr q.W q.U q.U= -q.D*q.B
  nz : q.B≠0
  pos : 0<q.D
  lo : q.root^2<q.D
  hi : q.D<(q.root+1)^2
  dom : q.Dominates

def row (r s k : ℤ) : Row := comb k 1 q.W (comb r s q.V q.U)

variable {q}

theorem OK.ns (g : q.OK) : ¬IsSquare q.D := by
  rintro ⟨t,ht⟩
  have ht' : q.D=|t|^2 := by rw [sq_abs,pow_two,ht]
  have lo := g.lo
  have hi := g.hi
  by_cases h : |t| ≤ q.root
  · have le := pow_le_pow_left₀ (abs_nonneg t) h 2
    omega
  have h' : q.root+1 ≤ |t| := by omega
  have : 0 ≤ q.root+1 := by
    by_contra! neg
    nlinarith only [lo,hi,neg]
  have le := pow_le_pow_left₀ this h' 2
  omega

theorem OK.total (g : q.OK) {r s : ℤ} (p : r^2-q.D*s^2=1) (k : ℤ) :
    G (q.row r s k)=G (comb r s q.V q.U)+3*q.B*k := by
  unfold row
  rw [cubic,linear,quadratic,g.norm,g.v,g.u,g.vv,g.vu,g.uu]
  linear_combination 3*q.B*k*p

theorem reduction {r s : ℤ} (q : Seed) (p : r^2-q.D*s^2=1) :
    -q.B*G (comb r s q.V q.U)=(q.a*r+q.b*s)*s^2+q.c*r+q.d*s := by
  rw [cubic]
  unfold a b c d
  linear_combination -q.B*(r*G q.V+3*s*tr q.V q.V q.U)*p

#print axioms OK.ns
#print axioms OK.total
#print axioms reduction
end Seed
end ThreeCubesResearch.CubicReturn.Taxicab
