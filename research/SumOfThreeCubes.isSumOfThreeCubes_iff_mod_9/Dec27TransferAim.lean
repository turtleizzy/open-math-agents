import Dec27TransferChange

/-! Any prescribed axis and any allowed sum class on a single norm. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M S J k m l : ℕ} {T t : ℤ} {V A : Eis} {F : ℕ → Eis} {b : ℤ}

theorem aim (ht : 1≤T) (hl : 24*(8*T+1)*T<(l:ℤ))
    (fp : Path b (8*T+1) S J l F) (mj : M∣J) (nj : m^(k+1)∣J)
    (sw : ∀ U : Eis, IsCoprime ((m^(k+1):ℕ):ℤ) U.norm → Switch M (m^(k+1)) V U)
    (cp : IsCoprime V.norm (F 0).norm)
    (pr : Primitive (V*F 0*A)) (dv : (m:ℤ)∣(V*F 0*A).norm)
    (ct : IsCoprime (m:ℤ) t) (cm : IsCoprime (m:ℤ) 3) (D : Eis) :
    ∃ R : Eis, Exchange M (V*F 0) R ∧ ell (R*A) ≡ t [ZMOD (m:ℤ)^(k+1)] ∧
       T^2*ell (R*A*D)^2≤(V*F 0*A).norm*D.norm := by
  rw [mul_assoc] at pr dv
  obtain ⟨W,nw,pw,ew,e⟩ := orient_unit dv pr ct cm sw
  let G (j : ℕ) := W*F j*A*D
  have w (j : ℕ) : (G j).norm=(V*F 0*A).norm*D.norm := by
    simp only [G,map_mul,nw,fp.norm j]
  obtain ⟨j,_,hh⟩ := path_near ht hl w (fun j hj =>
    (((fp.edge j hj).mul_left W).mul A).mul D)
  have rel := (fp.rel j).trans (fp.rel 0).symm
  have ex : Exchange M (F 0) (F j) :=
    ⟨fp.norm j,fp.prim j,rel.of_dvd (by exact_mod_cast mj)⟩
  have ex' : Exchange M V W := ⟨nw,pw,ew⟩
  have mark := ((Rel.refl W).mul (rel.of_dvd (by exact_mod_cast nj :
    (m:ℤ)^(k+1)∣(J:ℤ)))).mul (Rel.refl A)
  rw [←mul_assoc] at e
  exact ⟨W*F j,ex'.mul ex cp,(mark.1.add mark.2).trans e,hh⟩

#print axioms aim

end ThreeCubesResearch.ResidualTransfer
