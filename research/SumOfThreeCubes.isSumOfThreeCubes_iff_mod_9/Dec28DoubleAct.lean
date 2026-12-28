import Dec28DoubleFour

/-! Every eligible Eisenstein multiplier in the unit class acts on the anchor. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer
variable {n k C D t i K : ℤ} {P M : ℕ} {U : Vec ℤ} {H α β : Eis}

def Chart (n k C D : ℤ) (U : Vec ℤ) (M : ℕ) (β γ : Eis) :=
  ∃ j : ℤ, ∀ u : ℤ, j ≡ u [ZMOD 4*M*β.norm*(k^3-n)*γ.norm] →
    ∃ (Y d : ℤ) (X : Eis), D*Y=baseTop n C D u ∧
      β*X=γ*single n C D u U ∧ Y^3-n=d*X.norm ∧ ell X ≡ d [ZMOD M]

theorem Anchor.act (s : Anchor n P M k C D t U H) (r : Range n P M) (h : Level n)
    (eq : K=stride n C D M H) (ki : K∣i)
    (g : Good n P α.norm) (u : Rel K α 1)
    (ev : β=single n C D i U) (cm : IsCoprime β.norm α.norm) :
    Chart n k C D U M β (H*α) := by
  subst K
  obtain ⟨_,_,_,v⟩ := s.stride_spec r
  obtain ⟨z,q,w⟩ := unit_denominator (dvd_trans v ki) ev
  have e := u.of_dvd (dvd_trans (dvd_mul_right ..) v)
  have a := coprime_unit e.symm
  have c : IsCoprime (H*α).norm (ground n C D M) := by rw [map_mul];exact s.cop.mul_left a
  have b : Good n P (H*α).norm := by rw [map_mul];exact s.good.mul g
  have loc := local_of_roots r (roots_of_good r h b) b.pos c.of_mul_right_left c.of_mul_right_right
  have rel : Rel M (H*α) H := by
    simpa using (Rel.refl H).mul (e.of_dvd (ground_mod ..))
  exact s.seed.fraction r s.base s.mark loc rel ev w (by rw [map_mul];exact z.mul_right (q.mul_right cm))

#print axioms Anchor.act

end ThreeCubesResearch.CubicBalance
