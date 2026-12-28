import Dec28BalanceSelect

/-! Cancelling the two prescribed denominators in the cubic composition. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

structure Data (n C D : ℤ) (U : Vec ℤ) : Prop where
  square : mul n U U = ⟨C,-D,0⟩
  cpos : 0<C
  dpos : 0<D
  cop : IsCoprime D C
  anonzero : A n C D ≠ 0
  wpos : 0<W n C D
  root : ∃ z : ℤ, D∣C+3*z^2

structure Row (n C D r Y d : ℤ) (T V : Eis) (U : Vec ℤ) : Prop where
  base : C*A n C D ^ 2+3*r^2*B n C D r ^ 2 = D*A n C D ^ 2*Y
  factor : N n (G n C D r) = A n C D ^ 2*T.norm*(D^3*d)
  pair : psi n C D r U = (A n C D:Eis)^2*V
  eq : Y^3-n=d*(T*V).norm

variable {n C D r Y d : ℤ} {U : Vec ℤ} {T V : Eis}

theorem row_of_equations (h : Data n C D U)
    (hy : C*A n C D ^ 2+3*r^2*B n C D r ^ 2 = D*A n C D ^ 2*Y)
    (hd : N n (G n C D r) = A n C D ^ 2*T.norm*(D^3*d))
    (hp : psi n C D r U = (A n C D:Eis)^2*V) :
    Row n C D r Y d T V U := by
  refine ⟨hy,hd,hp,?_⟩
  have e := factor h.square hy
  rw [hd,hp,map_mul,map_pow,norm_intCast,Int.cast_id] at e
  rw [map_mul]
  apply mul_left_cancel₀
    (pow_ne_zero 3 (mul_ne_zero h.dpos.ne' (pow_ne_zero 2 h.anonzero)))
  linear_combination -e

#print axioms row_of_equations

end ThreeCubesResearch.CubicBalance
