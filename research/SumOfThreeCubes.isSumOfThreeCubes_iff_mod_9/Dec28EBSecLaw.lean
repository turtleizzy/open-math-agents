import Dec28EBSecForms

/-! Integral norm identities for secants. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

variable {n : ℤ} {P Q D : Point ℤ} {A U X K : Vec ℤ} {B V Y L : Vec Eis}

def partner (n : ℤ) (A : Vec ℤ) (B : Vec Eis) :=
  mul (n:Eis) (liftE A) (conj B)

theorem Project.aux (h : Project n A B P) :
    mul (n:Eis) B (partner n A B) = liftE (H P) := by
  rw [←h.row,cast_prod,cast_factor,partner,←prod_assoc,NormGrid.mul_comm (n:Eis) B,prod_assoc]

theorem transport (h : Project n A B P) (j : Project n U V Q)
    (u : S P≠0) (v : S Q≠0)
    (ka : mul n (mul n A U) X = K) (lb : mul (n:Eis) (mul (n:Eis) B V) Y = L)
    (a : N n K = S P*S Q*S D) (b : N (n:Eis) L = C P*C Q*C D)
    (r : mul n K (factor n L)=mul n (mul n (H P) (H Q)) (H D)) :
    Project n X Y D := by
  constructor
  · apply prod_cancel (show N n (mul n (H P) (H Q)) ≠ 0 by
      rw [NormGrid.norm_mul]; exact mul_ne_zero (h.regular u) (j.regular v))
    rw [←r,←ka,←lb,factor_mul,factor_mul,prod_shuffle n (mul n A U),
      prod_shuffle n A U,h.row,j.row]
  · apply mul_left_cancel₀ (mul_ne_zero (C_ne u) (C_ne v))
    rw [←b,←lb,NormGrid.norm_mul,NormGrid.norm_mul,h.col,j.col]
  apply mul_left_cancel₀ (mul_ne_zero u v)
  rw [←a,←ka,NormGrid.norm_mul,NormGrid.norm_mul,h.balance,j.balance]

def secA (n : ℤ) (A : Vec ℤ) (B : Vec Eis) (U : Vec ℤ) (V : Vec Eis) :=
  cross n A (factor n B) U (factor n V)

def secB (n : ℤ) (A : Vec ℤ) (B : Vec Eis) (U : Vec ℤ) (V : Vec Eis) :=
  cross (n:Eis) B (partner n A B) V (partner n U V)

theorem secA_mul (h : Project n A B P) (j : Project n U V Q) :
    mul n (mul n A U) (secA n A B U V)=deltaS P Q := by
  rw [secA,cross_mul,h.balance,j.balance,h.row,j.row];rfl

theorem secB_mul (h : Project n A B P) (j : Project n U V Q) :
    mul (n:Eis) (mul (n:Eis) B V) (secB n A B U V)=deltaC P Q := by
  rw [secB,cross_mul,h.col,j.col,h.aux,j.aux];rfl

/-- An integral polynomial operation on pairs of lifts gives
three times the homogeneous secant, including at common factors. -/
theorem secant (h : Project n A B P) (j : Project n U V Q) (u : S P≠0) (v : S Q≠0) :
    Project n (secA n A B U V) (secB n A B U V) (scale 3 (chord n P Q)) := by
  refine transport h j u v (secA_mul h j) (secB_mul h j) ?_ ?_ ?_
  · rw [S_delta,h.zero,j.zero,S_scale]; ring
  · rw [C_delta,h.zero,j.zero,C_scale]; push_cast; ring
  rw [H_delta,h.zero,j.zero]
  apply Vec.ext <;> simp [delta,diff,sc,plus]

#print axioms secant

end ThreeCubesResearch.FixedGrid
