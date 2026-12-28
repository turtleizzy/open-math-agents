import Dec28FractionAnchor

/-! Exclude collisions at the fixed primes through one common modulus. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer
variable {n C D m a b i : ℤ} {M : ℕ} {U : Vec ℤ} {α β H : Eis}

theorem coprime_unit (h : Rel m 1 α) : IsCoprime α.norm m := by
  have e := h.norm
  rw [map_one] at e
  exact (cop_mod (show IsCoprime m 1 from ⟨0,1,by ring⟩) e).symm

theorem ground_mod (n C D : ℤ) (M : ℕ) : (M:ℤ) ∣ ground n C D M :=
  dvd_mul_of_dvd_right (dvd_mul_left ..) _

theorem unit_numerator
    (ea : a ≡ 1 [ZMOD ground n C D M*H.norm]) (eb : b ≡ 0 [ZMOD ground n C D M*H.norm]) :
    IsCoprime (mass n a b) (ground n C D M) ∧ IsCoprime H.norm (mass n a b) ∧
      Rel M (H*numerator n a b) H := by
  have v := numerator_rel n ea eb
  have g := coprime_unit v.symm
  rw [numerator_norm] at g
  refine ⟨g.of_mul_right_left,g.of_mul_right_right.symm,?_⟩
  have e := v.of_dvd (dvd_trans (ground_mod ..) (dvd_mul_right ..))
  simpa using (Rel.refl H).mul e

theorem unit_denominator (di : ground n C D M*H.norm ∣ i)
    (ev : β=single n C D i U) :
    IsCoprime β.norm (D*(4*(M:ℤ))) ∧ IsCoprime β.norm H.norm ∧ Rel M 1 β := by
  subst β
  have e := single_mark n C D U di
  have cp := coprime_unit e
  have c := cp.of_mul_right_left
  unfold ground guardValue at c
  exact ⟨c.of_mul_right_left.of_mul_right_right.of_mul_right_left.mul_right c.of_mul_right_right,
    cp.of_mul_right_right,e.of_dvd (dvd_trans (ground_mod ..) (dvd_mul_right ..))⟩

#print axioms unit_numerator
#print axioms unit_denominator

end ThreeCubesResearch.CubicBalance
