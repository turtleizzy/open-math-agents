import Dec30QCReturnBinomial

/-! The discriminant and the coefficient multipliers are nonzero on the rational noncube locus. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

theorem nonzero_cubes (u : x ≠ 0) (v : y ≠ 0) (w : z ≠ 0) : x^3+y^3+z^3 ≠ 0 :=
  fun e => fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree x y (-z)
    u v (neg_ne_zero.mpr w) (by linear_combination e)

theorem disc_ne (h : ∀ i, A i ≠ 0) : disc (cubes A) ≠ 0 := by
  unfold disc cubes
  have neg (u : ℤ) : (-u)^3= -u^3 := by ring
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (nonzero_cubes (h 0) (h 1) (h 2)) ?_) ?_) ?_
  · simpa [sub_eq_add_neg,neg] using nonzero_cubes (h 0) (h 1) (neg_ne_zero.mpr (h 2))
  · simpa [sub_eq_add_neg,neg] using nonzero_cubes (h 0) (neg_ne_zero.mpr (h 1)) (h 2)
  · simpa [neg] using nonzero_cubes (neg_ne_zero.mpr (h 0)) (h 1) (h 2)

theorem Cone.disc (h : Cone α A v) : Bnd α 20 0 (Return.disc (cubes A)) := by
  have x := (h.small 0).pow 3
  have y := (h.small 1).pow 3
  have z := (h.small 2).pow 3
  exact ((((x.add y).add z).mul ((x.add y).sub z)).mul ((x.sub y).add z)).mul
    ((x.neg.add y).add z)

def factor (A : Vec) (i : Fin 3) :=
  18*cube A^2*A i*disc (cubes A)*Block.coeff A i^7

theorem Cone.price (h : Cone α A v) (i : Fin 3) : Bnd α 151 0 (factor A i) := by
  have z : Bnd α 17 0 (Block.coeff A i) :=
    (h.top.mul (h.top.sub ((h.small _).pow 3))).mul (h.top.sub ((h.small _).pow 3))
  have c := Bnd.base α (show |(18:ℤ)| ≤ 1000 by decide)
  exact (((c.mul (h.top.pow 2)).mul (h.small i)).mul h.disc).mul (z.pow 7)

theorem factor_ne (a : ∀ i, A i ≠ 0) (b : ∀ i, Block.coeff A i ≠ 0) (i : Fin 3) :
    factor A i ≠ 0 := by
  have y : cube A ≠ 0 := nonzero_cubes (a 0) (a 1) (a 2)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
    (pow_ne_zero 2 y)) (a i)) (disc_ne a)) (pow_ne_zero 7 (b i))

#print axioms disc_ne
#print axioms factor_ne
#print axioms Cone.price

end
end Return

end ThreeCubesResearch.QC
