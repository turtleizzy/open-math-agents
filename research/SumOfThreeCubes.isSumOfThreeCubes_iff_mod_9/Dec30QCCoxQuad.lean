import Dec30QCCoxArms

/-! Eighteen homogeneous quadrics and the two vector identities that survive eliminating the filling variables. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary

/-- Nine ordinary and nine Eisenstein integer coordinates. -/
structure Block where
  A : Vec ℤ
  D : Vec ℤ
  V : Vec ℤ
  B : Vec Eis
  E : Vec Eis
  H : Vec Eis

/-- Two equations over the cubic order and two over its Eisenstein extension. -/
structure Quad (n a : ℤ) (q : Eis) (j : Block) : Prop where
  dv : mul n j.D j.V=sc (q.norm^2) (realArm n a j.A j.B)
  av : mul n j.A j.V=sc (a^2) (realArm n q.norm j.D j.E)
  eh : mul (n:Eis) j.E j.H=sc (W*q) (leftArm n a j.A j.B)
  ah : sc (star q) (mul (n:Eis) (turn j.A) j.H)=sc ((a:Eis)^2) (rightArm n q j.D j.E)

/-- The sole cubic coefficient to be prescribed. -/
def mark (n : ℤ) (j : Block) := (mul n j.A (R n j.B)).s

structure View (P T : Vec ℤ) (u v : ℤ) (γ : Eis) : Prop where
  line : delta (scalar u) P=delta (scalar v) T
  turnLine : delta (scalar (u:Eis)) (sc (star W) (turn P))=
    delta (scalar (star W*γ)) (liftE T)

theorem squash (n a : ℤ) (A : Vec ℤ) (B : Vec Eis) :
    mul n A (realArm n a A B)=delta (scalar (N n A)) (sc a (mul n A (R n B))) := by
  rw [realArm,mul_delta,mul_adj',sc_mul]

theorem squash_left (n a : ℤ) (A : Vec ℤ) (B : Vec Eis) :
    mul (n:Eis) (turn A) (leftArm n a A B)=
      delta (scalar ((N n A:ℤ):Eis)) (sc (star W*a) (turn (mul n A (R n B)))) := by
  rw [leftArm,mul_delta,mul_adj',sc_mul,←turn_mul,norm_turn]

theorem squash_right (n : ℤ) (q : Eis) (D : Vec ℤ) (E : Vec Eis) :
    mul (n:Eis) E (rightArm n q D E)=
      delta (scalar (star q*N (n:Eis) E)) (sc W (liftE (mul n D (R n E)))) := by
  rw [rightArm,mul_delta,sc_mul,mul_adj',sc_mul,mixed_mul,sc_scalar]

theorem view {n a : ℤ} {q : Eis} {j : Block} (h : Quad n a q j) :
    View (sc (q.norm^2*a) (mul n j.A (R n j.B))) (sc (a^2*q.norm) (mul n j.D (R n j.E)))
      (q.norm^2*N n j.A) (a^2*N n j.D)
      ((a:Eis)^2*q.norm*star q*N (n:Eis) j.E) := by
  constructor
  · have e := swap n j.A j.D j.V
    rw [h.dv,h.av,sc_mul,sc_mul,squash,squash,sc_delta,sc_delta,
      sc_scalar,sc_scalar,sc_sc,sc_sc] at e
    exact e
  · have e := congrArg (sc (star q)) (swap (n:Eis) (turn j.A) j.E j.H)
    rw [h.eh,sc_mul,←sc_mul (n:Eis) (star q) j.E,h.ah,sc_mul,squash_left,squash_right] at e
    have k := congrArg (sc ((q.norm:Eis)*star W)) e
    simp only [sc_sc,sc_delta,sc_scalar] at k
    rw [turn_sc,lift_sc,sc_sc]
    simp only [Int.cast_mul,Int.cast_pow,NormGrid.norm_eis] at k ⊢
    convert k using 2 <;> try congr 1
    all_goals ring_nf
    · linear_combination -(q^2*star q^2*((N n j.A:ℤ):Eis))*Wnorm
    · linear_combination -(star W*q^2*star q^2*(a:Eis))*Wnorm
    · linear_combination -((a:Eis)^2*q*star q)*Wnorm

#print axioms view

end Cox

end ThreeCubesResearch.QC
