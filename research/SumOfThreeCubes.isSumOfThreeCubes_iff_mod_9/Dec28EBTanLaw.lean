import Dec28EBTanJet

/-! A tangent transfer with two exact divisibilities and its polynomial specialization. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

variable {n : ℤ} {P D : Point ℤ} {A U X : Vec ℤ} {B V Y : Vec Eis}

private theorem row_tangent (n f g : ℤ) (X Y : Vec ℤ) :
    plus (delta (prod3 n X) (prod3 n Y) f 0)
        (mul n (mul n X Y) (sc 3 (delta Y X 0 g))) =
      mul n (mul n Y Y) (delta X Y f (3*g)) := by
  apply Vec.ext <;> simp only [plus,prod3,delta,diff,mul,sc] <;> ring

/-- The tangent transfer only needs two exact divisibilities in
the cubic orders, and hence also works with a nonsaturated jet. -/
theorem tangent_quotients (h : Project n A B P) (u : S P≠0) (m : mix n P D=0)
    (ka : mul n (mul n A A) X=deltaS D P)
    (lb : mul (n:Eis) (mul (n:Eis) B B) Y=deltaC D P) :
    Project n X Y (move n P D) := by
  refine transport h h u u ka lb ?_ ?_ ?_
  · rw [S_delta,h.zero,chord_comb,S_comb,m,move,S_comb]
    ring
  · rw [C_delta,h.zero,chord_comb,C_comb,m,move,C_comb]
    push_cast
    ring
  rw [H_delta,h.zero,chord_comb,H_scale,H_comb,m,move,H_comb]
  exact row_tangent _ _ _ _ _

/-- The lifted tangent map is integral with no factor of three. -/
theorem tangent (h : Project n A B P) (j : Jet n A B U V D) (u : S P≠0) :
    Project n (tanA n A B U V) (tanB n A B U V) (move n P D) :=
  tangent_quotients h u (j.polar h) (tanA_mul h j) (tanB_mul h j)

#print axioms tangent_quotients
#print axioms tangent

end ThreeCubesResearch.FixedGrid
