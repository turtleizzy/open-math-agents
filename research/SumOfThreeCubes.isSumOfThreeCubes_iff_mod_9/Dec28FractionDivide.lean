import Dec28FractionTwist
import Dec28MarkedMark

/-! A congruent specialization absorbs an Eisenstein denominator and preserves the mark. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D t i m Y d : ℤ} {U : Vec ℤ} {β γ V : Eis}

theorem absorbs (h : Rel β.norm β V) : β ∣ V := by
  obtain ⟨a,ea⟩ := Int.modEq_iff_dvd.mp h.1
  obtain ⟨b,eb⟩ := Int.modEq_iff_dvd.mp h.2
  have eq : (β.norm:Eis)=β*star β := by simpa using algebraMap_norm_eq_mul_star β
  refine ⟨1+star β*(⟨a,b⟩:Eis),?_⟩
  rw [mul_add,mul_one,← mul_assoc,← eq]
  apply QuadraticAlgebra.ext <;> simp <;> linarith

theorem single_divides (e : i ≡ t [ZMOD (single n C D i U).norm]) :
    single n C D i U ∣ single n C D t U := by
  have s : Same (single n C D i U).norm C D C D U U :=
    ⟨Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
  exact absorbs (s.pair e n)

theorem quotient (row : Y^3-n=d*(γ*V).norm) (div : β ∣ V)
    (mark : ell (γ*V) ≡ d [ZMOD m]) (one : Rel m 1 β) :
    ∃ X : Eis, β*X=γ*V ∧ Y^3-n=d*β.norm*X.norm ∧ ell X ≡ d*β.norm [ZMOD m] := by
  obtain ⟨W,rfl⟩ := div
  refine ⟨γ*W,by ring,?_,?_⟩
  · rw [row,map_mul,map_mul,map_mul]
    ring
  have b : Rel m (γ*W) (γ*(β*W)) := by
    simpa only [one_mul] using (Rel.refl γ).mul (one.mul (Rel.refl W))
  have e : ell (γ*W) ≡ ell (γ*(β*W)) [ZMOD m] := b.1.add b.2
  exact (e.trans mark).trans (by simpa only [map_one,mul_one] using one.norm.mul_left d)

end ThreeCubesResearch.CubicBalance
