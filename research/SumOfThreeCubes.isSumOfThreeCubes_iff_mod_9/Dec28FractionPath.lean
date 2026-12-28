import Dec28FractionGrid

/-! Every value on one explicit progression gives an integral quotient with the prescribed mark. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t i : ℤ} {P M : ℕ} {U : Vec ℤ} {H β γ : Eis}

theorem Seed.fraction (s : Seed n P k C D U) (r : Range n P M) (h : BaseResidue n P t)
    (m : Mark n M k t H) (l : Local n C D (4*M) γ) (rel : Rel M γ H)
    (eb : β=single n C D i U) (one : Rel M 1 β)
    (cp : IsCoprime β.norm (D*(4*(M:ℤ))*γ.norm)) :
    ∃ b : ℤ, ∀ u : ℤ, b ≡ u [ZMOD 4*M*β.norm*(k^3-n)*γ.norm] →
      ∃ (Y d : ℤ) (X : Eis), D*Y=baseTop n C D u ∧
        β*X=γ*single n C D u U ∧ Y^3-n=d*X.norm ∧ ell X ≡ d [ZMOD M] := by
  obtain ⟨_,dv,dl⟩ := s.support r
  obtain ⟨q,hq⟩ := l.root
  obtain ⟨j,ej,cj⟩ := l.phase
  obtain ⟨w,ew⟩ := root_lift s.data.square hq ej cj
  obtain ⟨z,dz⟩ := s.data.root
  obtain ⟨b,path⟩ := fraction_crt
    (s.data.coprime_A.of_isCoprime_of_dvd_left dv) dl
    (cp.of_mul_right_left.of_mul_right_left.symm.of_isCoprime_of_dvd_left dv)
    (l.sep.of_mul_right_left.of_mul_right_left.of_isCoprime_of_dvd_right dv)
    l.sep.of_mul_right_left.of_mul_right_right l.sep.of_mul_right_right
    cp.of_mul_right_right.symm cp.of_mul_right_left.of_mul_right_right z w t i
  refine ⟨b,?_⟩
  intro u eu
  obtain ⟨et,ei,ez,em⟩ := path u eu
  have dr := s.combine (h.trans r (et.of_dvd (dvd_mul_left ..)))
    ((((ez.pow 2).mul_left 3).add_left C).dvd_iff.mp (dvd_trans dv dz))
  obtain ⟨y,g,f,_,_⟩ := s.data.single_row dr
  have dm := ew _ em
  rw [f.factor,map_one,mul_one,←mul_assoc] at dm
  obtain ⟨d,hd⟩ := l.more.2.dvd_of_dvd_mul_left dm
  have row := f.transfer d hd
  have marked := m s (Int.ModEq.refl _) et rel row
  have div : β ∣ single n C D u U := by subst β;exact single_divides ei
  obtain ⟨X,eX,eY,eM⟩ := quotient row.eq div marked one
  exact ⟨y,_,X,row.plain s.data.anonzero,eX,eY,eM⟩

#print axioms Seed.fraction

end ThreeCubesResearch.CubicBalance
