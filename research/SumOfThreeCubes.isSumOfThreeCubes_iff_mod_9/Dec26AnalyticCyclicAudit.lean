import Dec26CyclicSpecialization
import Mathlib.FieldTheory.RatFunc.Basic

/-! An independent bridge between the cleared identities in the cyclic
descent and their literal statements in the field of rational functions. -/
namespace ThreeCubesResearch.Dec26AnalyticCyclicAudit
open Polynomial CyclicNorm CyclicField

private noncomputable abbrev emb := algebraMap ℚ[X] (RatFunc ℚ)

private theorem emb_ne {d : ℚ[X]} (h : d ≠ 0) : emb d ≠ 0 := by
  intro he
  exact h (RatFunc.algebraMap_injective ℚ (by simpa using he))

private theorem common (x y : RatFunc ℚ) :
    ∃ a b d : ℚ[X], d ≠ 0 ∧ emb a = x * emb d ∧ emb b = y * emb d := by
  have ha := (div_eq_iff (emb_ne x.denom_ne_zero)).mp x.num_div_denom
  have hb := (div_eq_iff (emb_ne y.denom_ne_zero)).mp y.num_div_denom
  refine ⟨x.num*y.denom,y.num*x.denom,x.denom*y.denom,
    mul_ne_zero x.denom_ne_zero y.denom_ne_zero,?_,?_⟩
  · simp only [map_mul,ha,mul_assoc]
  · simp only [map_mul,hb]; ring

theorem rational_pair (f : ℚ[X]) :
    Pair f ↔ ∃ x y : RatFunc ℚ, emb f = x^3+y^3 := by
  constructor
  · rintro ⟨a,b,d,hd,h⟩
    refine ⟨emb a / emb d,emb b / emb d,?_⟩
    have e := congrArg emb h
    simp only [map_add,map_pow,map_mul] at e
    rw [div_pow,div_pow,← add_div,e]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ (emb_ne hd))).symm
  · rintro ⟨x,y,e⟩
    obtain ⟨a,b,d,hd,ha,hb⟩ := common x y
    refine ⟨a,b,d,hd, RatFunc.algebraMap_injective ℚ ?_⟩
    simp only [map_add,map_pow,map_mul,ha,hb,e]
    ring

theorem rational_section (f : ℚ[X]) :
    Section f ↔ ∃ x y : RatFunc ℚ, emb f = form x y := by
  constructor
  · rintro ⟨a,b,d,hd,h⟩
    refine ⟨emb a / emb d,emb b / emb d,?_⟩
    have e := congrArg emb h
    unfold form at e ⊢
    simp only [map_mul,map_sub,map_pow,map_ofNat] at e
    field_simp [emb_ne hd]
    linear_combination e
  · rintro ⟨x,y,e⟩
    obtain ⟨a,b,d,hd,ha,hb⟩ := common x y
    refine ⟨a,b,d,hd, RatFunc.algebraMap_injective ℚ ?_⟩
    unfold form at e ⊢
    simp only [map_mul,map_sub,map_pow,map_ofNat,ha,hb,e]
    ring

theorem iff_over_rational_functions {f : ℚ[X]} {q : ℚ}
    (hi : Irreducible (liftQ f)) (hc : f.leadingCoeff=q^3) :
    (∃ x y : RatFunc ℚ, algebraMap ℚ[X] (RatFunc ℚ) f=x^3+y^3) ↔
      ∃ u v : RatFunc ℚ, algebraMap ℚ[X] (RatFunc ℚ) f=u^3-9*u*v^2-9*v^3 :=
  (rational_pair f).symm.trans ((pair_iff_section hi hc).trans (rational_section f))

theorem rational_function_specializations {f : ℚ[X]} {q : ℚ}
    (hi : Irreducible (liftQ f)) (hc : f.leadingCoeff=q^3)
    (h : ∃ x y : RatFunc ℚ, algebraMap ℚ[X] (RatFunc ℚ) f=x^3+y^3) (t : ℚ) :
    ∃ u v : ℚ, f.eval t=u^3-9*u*v^2-9*v^3 :=
  all_specializations hi hc ((rational_pair f).mpr h) t

end ThreeCubesResearch.Dec26AnalyticCyclicAudit
#print axioms ThreeCubesResearch.Dec26AnalyticCyclicAudit.iff_over_rational_functions
#print axioms ThreeCubesResearch.Dec26AnalyticCyclicAudit.rational_function_specializations
