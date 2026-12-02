import CubicGapChange

/-! Parallel translates in a direction orthogonal to the gradient of a
binary cubic have identical leading and quadratic coefficients. Distinct
translates in this family define coprime irreducible polynomials. -/
namespace ThreeCubesResearch.CubicClusterRows

open Polynomial PrimeDenominatorForms SquarefreeCubicSector SquarefreeCubicSeparation

def row (a b c d r s t : ℤ) : Cubic :=
  pullback ![a,b,c,d] 1 0 (r+b*t) (s-3*a*t)

theorem value (a b c d r s t x y : ℤ) :
    evaluate (row a b c d r s t) x y =
      form a b c d (x+(r+b*t)*y) ((s-3*a*t)*y) := by
  unfold row
  rw [evaluate_pullback]
  simp [evaluate]

theorem lead (a b c d r s t : ℤ) : row a b c d r s t 0=a := by
  simp [row,pullback,evaluate,form]

theorem second (a b c d r s t : ℤ) : row a b c d r s t 1=3*a*r+b*s := by
  simp [row,pullback,polar]
  ring

theorem irreducible_row {a b c d r s t : ℤ} (ha : a≠0)
    (nf : CubicGapOrbit.Nonvanishing a b c d) (side : s-3*a*t≠0) :
    Irreducible (rationalPolynomial (row a b c d r s t)) := by
  apply irred_of_nonzero ((lead ..).trans_ne ha)
  intro x y hy
  change evaluate (row a b c d r s t) x y≠0
  rw [value]
  exact nf _ _ (Or.inr (mul_ne_zero side hy))

private theorem recover {f g : Cubic} (he : rationalPolynomial f=rationalPolynomial g)
    (x y : ℤ) (hy : y≠0) : evaluate f x y=evaluate g x y := by
  have nz : (y:ℚ)≠0 := by exact_mod_cast hy
  have h := congrArg (eval ((x:ℚ)/y)) he
  simp only [rationalPolynomial,polynomial,eval_add,eval_mul,eval_pow,eval_X,eval_C] at h
  field_simp at h
  unfold evaluate form
  exact_mod_cast (show (f 0:ℚ)*(x:ℚ)^3+f 1*(x:ℚ)^2*y+f 2*x*(y:ℚ)^2+f 3*(y:ℚ)^3=
    (g 0:ℚ)*(x:ℚ)^3+g 1*(x:ℚ)^2*y+g 2*x*(y:ℚ)^2+g 3*(y:ℚ)^3 by linear_combination h)

theorem horizontal_value (a b c d r s t : ℤ) :
    evaluate (row a b c d r s t) (-(3*a*r+b*s)) (3*a)=
      form a b c d (-b) (3*a)*(s-3*a*t)^3 := by
  rw [value]
  unfold form
  ring

theorem coprime_rows {a b c d r s t u : ℤ} (ha : a≠0)
    (nf : CubicGapOrbit.Nonvanishing a b c d) (side : s-3*a*t≠0) (diff : t≠u) :
    IsCoprime (rationalPolynomial (row a b c d r s t)) (rationalPolynomial (row a b c d r s u)) := by
  let f := row a b c d r s t
  let g := row a b c d r s u
  let P := rationalPolynomial f
  let Q := rationalPolynomial g
  have irr := irreducible_row (r:=r) ha nf side
  apply irr.coprime_iff_not_dvd.mpr
  intro dv
  have eqlead : f 0=g 0 := (lead ..).trans (lead ..).symm
  have nz : (f 0:ℚ)≠0 := by exact_mod_cast ((lead ..).trans_ne ha : f 0≠0)
  have deg : P.natDegree=3 := by
    dsimp only [P,rationalPolynomial,polynomial]
    compute_degree!
    exact (lead ..).trans_ne ha
  have sub : Q-P = C ((g 1:ℚ)-f 1)*X^2+C ((g 2:ℚ)-f 2)*X+C ((g 3:ℚ)-f 3) := by
    dsimp only [P,Q,rationalPolynomial,polynomial]
    rw [eqlead]
    simp only [map_sub]
    ring
  have small : (Q-P).natDegree≤2 := by rw [sub]; compute_degree
  have same : P=Q := by
    by_contra ne
    have bound := natDegree_le_of_dvd (dvd_sub (show P∣Q from dv) (dvd_refl P)) (sub_ne_zero.mpr (Ne.symm ne))
    omega
  have same_value := recover (f:=f) (g:=g) same (-(3*a*r+b*s)) (3*a) (mul_ne_zero (by decide) ha)
  change evaluate (row a b c d r s t) _ _=evaluate (row a b c d r s u) _ _ at same_value
  simp only [horizontal_value] at same_value
  have nonzero := nf (-b) (3*a) (Or.inr (mul_ne_zero (by decide) ha))
  have cubes := mul_left_cancel₀ nonzero same_value
  have equal : s-3*a*t=s-3*a*u := (Odd.pow_inj (by decide : Odd 3)).mp cubes
  exact diff (mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) ha) (by linarith : 3*a*t=3*a*u))

#print axioms coprime_rows
end ThreeCubesResearch.CubicClusterRows
