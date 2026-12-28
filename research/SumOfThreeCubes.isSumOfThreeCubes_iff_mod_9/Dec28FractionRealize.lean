import Dec28FractionUnits

/-! The ratio of two moving Eisenstein integers acts on a marked row with an explicit period. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer
variable {n k C D t a b i : ℤ} {P M : ℕ} {U : Vec ℤ} {H β : Eis}

theorem Anchor.realize (s : Anchor n P M k C D t U H) (r : Range n P M) (h : Level n)
    (di : ground n C D M*H.norm ∣ i)
    (ea : a ≡ 1 [ZMOD ground n C D M*H.norm]) (eb : b ≡ 0 [ZMOD ground n C D M*H.norm])
    (pos : 0<mass n a b) (cp : IsCoprime (mass n a b) a)
    (ev : β=single n C D i U) (cm : IsCoprime β.norm (mass n a b)) :
    ∃ j : ℤ, ∀ u : ℤ, j ≡ u [ZMOD 4*M*β.norm*(k^3-n)*(H.norm*mass n a b)] →
      ∃ (Y d : ℤ) (X : Eis), D*Y=baseTop n C D u ∧
        β*X=H*numerator n a b*single n C D u U ∧ Y^3-n=d*X.norm ∧ ell X ≡ d [ZMOD M] := by
  obtain ⟨g,c,v⟩ := unit_numerator ea eb
  obtain ⟨z,q,w⟩ := unit_denominator di ev
  have e : (H*numerator n a b).norm=H.norm*mass n a b := by rw [map_mul,numerator_norm]
  have cg := s.cop.mul_left g
  have loc : Local n C D (4*M) (H*numerator n a b) := by
    apply local_of_roots r
    · rw [e];exact (roots_of_good r h s.good).mul (mass_roots cp) c
    · rw [e];exact mul_pos s.good.pos pos
    · rw [e];exact cg.of_mul_right_left
    · rw [e];exact cg.of_mul_right_right
  rw [← e]
  exact s.seed.fraction r s.base s.mark loc v ev w (by rw [e];exact z.mul_right (q.mul_right cm))

#print axioms Anchor.realize

end ThreeCubesResearch.CubicBalance
