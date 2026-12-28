import Dec28MarkedDraw

/-! The factor four lost in recovering normalized coefficients is uniform in the level. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {u l F G' y m : ℤ} {Q : ℕ} {V : Vec ℤ}

structure Same (m C D F G' : ℤ) (U V : Vec ℤ) : Prop where
  c : C ≡ F [ZMOD m]
  d : D ≡ G' [ZMOD m]
  re : U.r ≡ V.r [ZMOD m]
  lin : U.s ≡ V.s [ZMOD m]
  quad : U.t ≡ V.t [ZMOD m]

theorem Seed.same (s : Seed n P k C D U) (j : Seed n Q l F G' V)
    (e : k ≡ l [ZMOD 4*m]) : Same m C D F G' U V := by
  have h : scaleTwo n ≠ 0 ∧ scaleTwo n ∣ 4 ∧ scaleTwo n ^ 2 ∣ 4 := by
    unfold scaleTwo
    split <;> decide
  have m₁ := mul_dvd_mul h.2.1 (dvd_refl m)
  have m₂ := mul_dvd_mul h.2.2 (dvd_refl m)
  refine ⟨Int.ModEq.mul_left_cancel' (pow_ne_zero 2 h.1) ?_,
    Int.ModEq.mul_left_cancel' (pow_ne_zero 2 h.1) ?_,
    Int.ModEq.mul_left_cancel' h.1 ?_,Int.ModEq.mul_left_cancel' h.1 ?_,
    Int.ModEq.mul_left_cancel' h.1 ?_⟩
  · rw [s.chart.c,j.chart.c]
    exact ((e.pow 4).add (e.mul_left (8*n))).of_dvd m₂
  · rw [s.chart.d,j.chart.d]
    exact (((e.pow 3).sub_right n).mul_left 4).of_dvd m₂
  · rw [s.re,j.re]
    exact (e.pow 2).neg.of_dvd m₁
  · rw [s.lin,j.lin]
    exact (e.mul_left 2).of_dvd m₁
  rw [s.quad,j.quad]

theorem Same.aval (h : Same m C D F G' U V) (n : ℤ) :
    A n C D ≡ A n F G' [ZMOD m] :=
  (h.c.pow 3).add ((h.d.pow 3).mul_left n)

theorem Same.top (h : Same m C D F G' U V) (e : t ≡ u [ZMOD m]) (n : ℤ) :
    baseTop n C D t ≡ baseTop n F G' u [ZMOD m] := by
  have b := (((h.c.pow 3).mul_left 2).sub ((h.d.pow 3).mul_left n)).add
    (((h.c.pow 2).mul_left 3).mul (((h.aval n).mul e).pow 2))
  exact h.c.add (((e.mul b).pow 2).mul_left 3)

#print axioms Seed.same
#print axioms Same.top

end ThreeCubesResearch.CubicBalance
