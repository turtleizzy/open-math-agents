import Dec30IXKummer

/-! No polynomial of degree at most 2r can have a root whose r-th power meets the stated radical and degree-six conditions. -/
namespace ThreeCubesResearch.IX.Binomial

open Polynomial IntermediateField
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

lemma multiply (F : IntermediateField K E) {x : E} (hx : IsIntegral K x)
    (hF : F ≤ K⟮x⟯) :
    (minpoly K x).natDegree = Module.finrank K F * (minpoly F x).natDegree := by
  have h : (F⟮x⟯).restrictScalars K = K⟮x⟯ := by
    rw [restrictScalars_adjoin_eq_sup, sup_eq_right.mpr hF]
  rw [← adjoin.finrank hx, ← adjoin.finrank (hx.tower_top : IsIntegral F x),
      Module.finrank_mul_finrank]
  exact congrArg (fun A : IntermediateField K E => Module.finrank K A) h.symm

theorem obstruction (F : IntermediateField K E) {x : E}
    (hF : F ≤ K⟮x⟯) (h6 : Module.finrank K F = 6)
    {S : Type*} [Field S] [Algebra F S] [Algebra S E] [IsScalarTower F S E]
    {i a : S} (hi : i^2 = -1) (h4 : ∀ b : S, b^4 ≠ a)
    (ho : ∀ p : ℕ, p.Prime → Odd p → ∀ b : S, b^p ≠ a)
    {r : ℕ} (hr : r ≠ 0) (hx : x^r=algebraMap S E a)
    {P : K[X]} (hp : P ≠ 0) (hd : P.natDegree ≤ 2*r) : aeval x P ≠ 0 := by
  intro he
  have hxi : IsIntegral K x := IsAlgebraic.isIntegral ⟨P,hp,he⟩
  have hxi' : IsIntegral F x := hxi.tower_top
  have ha := degree hi h4 ho hr hx
  have hb := natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F S x)
        ((Polynomial.map_ne_zero_iff (algebraMap F S).injective).mpr (minpoly.ne_zero hxi'))
  rw [natDegree_map] at hb
  have hc := natDegree_le_of_dvd (minpoly.dvd K x he) hp
  rw [multiply F hxi hF,h6] at hc
  omega

#print axioms multiply
#print axioms obstruction

end

end ThreeCubesResearch.IX.Binomial
