import Dec28SingleBound

/-! The square-denominator progression cannot close inside this relative window. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D r t Y d L : ℤ} {U : Vec ℤ} {V T : Eis}

theorem Row.square_no (w : Row n C D r Y d T V U) (h : Data n C D U)
    (hd : 2≤D) (q : (|n| +2)*D<C)
    (p : 2≤L) (hw : Near L (D^3*T.norm*(T.re+T.im)) (C^3))
    (e : A n C D ^ 2∣r) : d≠(T*V).re+(T*V).im := by
  intro eq
  rw [sq] at e
  have dv := w.necessary h.anonzero e eq
  have le := Int.le_of_dvd (abs_pos.mpr (h.constant_ne hd _))
    (show A n C D ∣ |W n C D-D^3*f T| by simpa using dv)
  exact (h.constant_bound q p hw).not_ge le

#print axioms Row.square_no

end ThreeCubesResearch.CubicBalance
