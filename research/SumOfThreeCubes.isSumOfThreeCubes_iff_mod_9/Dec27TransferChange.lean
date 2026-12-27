import Dec27TransferOrient

/-! Replacing one primitive factor while preserving the rest of a clean decomposition. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b Y d : ℤ} {V W A : Eis}

structure Exchange (M : ℕ) (V W : Eis) : Prop where
  norm : W.norm=V.norm
  primitive : Primitive W
  rel : Rel M W V

theorem Exchange.mul {V' W' : Eis} (v : Exchange M V W) (v' : Exchange M V' W')
    (cp : IsCoprime V.norm V'.norm) : Exchange M (V*V') (W*W') :=
  ⟨by rw [map_mul,map_mul,v.norm,v'.norm],v.primitive.mul v'.primitive
    (by rw [v.norm,v'.norm];exact cp),v.rel.mul v'.rel⟩

theorem Exchange.refl (M : ℕ) (h : Primitive V) : Exchange M V V := ⟨rfl,h,Rel.refl _⟩

theorem Clean.change (h : Clean b P M Y d (V*A)) (cp : IsCoprime V.norm A.norm)
    (e : Exchange M V W) : Clean b P M Y d (W*A) := by
  have w : (W*A).norm=(V*A).norm := by rw [map_mul,map_mul,e.norm]
  have rel := e.rel.mul (Rel.refl A)
  have pa : Primitive A := by
    have v : IsCoprime (V*A) (star (V*A)) := h.primitive
    rw [star_mul] at v
    exact (v.of_isCoprime_of_dvd_left (dvd_mul_left _ _)).of_isCoprime_of_dvd_right (dvd_mul_right _ _)
  exact ⟨⟨h.input,h.cofactor,by rw [w];exact h.factor,by rw [w];exact h.eq,
    (rel.1.add rel.2).trans h.mark⟩,e.primitive.mul pa (by rw [e.norm];exact cp),
    by rw [w];exact h.coprime⟩

#print axioms Clean.change

end ThreeCubesResearch.ResidualTransfer
