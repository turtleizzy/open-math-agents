import HBMTranslatedNormHeight
import HBMTranslatedLatticeBox

/-! Cubic-field local squared divisor moment with only the published
coordinate-height assumption; weighted cross-product incidence in two cubes. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedCrossMoment
open Finset NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedIdealRefinement
  HBMTranslatedPrimitiveTriples HBMTranslatedLowClassEnergy HBMTranslatedLatticeBox
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

theorem cube_moment (degree : Module.finrank ℚ K=3) (J : NZ K) (e : J.val≃ₗ[ℤ]Vec) (A : ℕ) :
    ∃ C : ℝ,∃ P : ℕ,0≤C ∧ ∀ (S : ℕ) (_s4 : 4≤S) (z : Vec) (_zh : ∀ i,(z i).natAbs≤S^A)
    (U : Finset (idealSet K J)) (_box : ∀ t∈U,∀ i,z i≤coordinates e t i ∧ coordinates e t i<z i+S),
    (∑ t ∈ U,((divs K (represented K J t)).card:ℝ)^2)≤C*S^3*((Nat.log 2 S:ℝ)+1)^P := by
  obtain ⟨B,act⟩ := HBMTranslatedNormHeight.height_bound degree J e
  obtain ⟨L,lp,mom⟩ := HBMTranslatedLocalIdealMoment.square_moment K
  let d := B+3*(A+2)
  let P := 2^(2*(4*d+1))
  refine ⟨4^(4*d+1)*8*L^P,P,mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (pow_nonneg lp _),?_⟩
  intro S s4 z zh U box
  have sl : 1≤S := by omega
  have ca : B≤S^B := B.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have h1 : S^A≤S^(A+1) := Nat.pow_le_pow_right sl (by omega)
  have h2 : S≤S^(A+1) := le_self_pow₀ sl (by omega)
  have h3 : S^A+S≤S^(A+2) := by
    rw [show A+2=(A+1)+1 by omega,pow_succ]
    nlinarith only [h1,h2,Nat.mul_le_mul_left (S^(A+1)) (show 2≤S by omega)]
  have vsize (t) (ht : t∈U) : norm K (represented K J t)≤S^d := by
    have hi (i) : (coordinates e t i).natAbs≤S^(A+2) := by
      obtain ⟨lo,up⟩ := box t ht i
      let x := coordinates e t i
      have ep : (x-z i).natAbs≤S := by
        have ee := Int.eq_natAbs_of_nonneg (show 0≤x-z i by omega)
        omega
      have tr := Int.natAbs_add_le (z i) (x-z i)
      rw [add_sub_cancel] at tr
      exact tr.trans ((Nat.add_le_add (zh i) ep).trans h3)
    apply (act t _ hi).trans ((Nat.mul_le_mul_right _ ca).trans_eq ?_)
    dsimp only [d];rw [←pow_mul,←pow_add,Nat.mul_comm (A+2) 3]
  have main := mom d S s4 J e z U box vsize
  apply main.trans_eq
  dsimp only [P];rw [mul_pow];ring

theorem weighted_cross (degree : Module.finrank ℚ K=3) (J : NZ K) (e : J.val≃ₗ[ℤ]Vec) (A : ℕ) :
    ∃ C : ℝ,∃ P : ℕ,0≤C ∧ ∀ {m S : ℕ} [NeZero m] (_ms : m≤S) (_s4 : 4≤S)
    (z₁ z₂ : Vec) (_zh : ∀ i,(z₁ i).natAbs≤S^A) (U : Finset (idealSet K J))
    (_box₁ : ∀ t∈U,∀ i,z₁ i≤coordinates e t i ∧ coordinates e t i<z₁ i+S)
    (_prim : ∀ t∈U,Primitive (represented K J t)) (W : Finset Vec)
    (_box₂ : ∀ v∈W,∀ i,z₂ i≤v i ∧ v i<z₂ i+S),
    (∑ t ∈ U,((divs K (represented K J t)).card:ℝ)^2*(W.filter (minors m (coordinates e t))).card)≤
      C*(S:ℝ)^6*((Nat.log 2 S:ℝ)+1)^P/(m:ℝ)^2 := by
  obtain ⟨C,P,cp,mom⟩ := cube_moment degree J e A
  refine ⟨8*C,P,by positivity,?_⟩
  intro m S inst ms s4 z₁ z₂ zh U b₁ prim W b₂
  have mp : (0:ℝ)< m := by exact_mod_cast NeZero.pos m
  have q : ((S/m:ℕ):ℝ)≤(S:ℝ)/m := (le_div_iff₀ mp).2 (by exact_mod_cast Nat.div_mul_le_self S m)
  have lo : 1≤(S:ℝ)/m := (one_le_div mp).2 (by exact_mod_cast ms)
  have each (t) (ht : t∈U) : ((W.filter (minors m (coordinates e t))).card:ℝ)≤8*(S:ℝ)^3/(m:ℝ)^2 := by
    have f := cross_fiber (m:=m) z₂ W b₂ (coordinates e t) ((primitive_iff e t).1 (prim t ht))
    calc
      _ ≤ (((S/m:ℕ):ℝ)+1)^3*m := by exact_mod_cast f
      _ ≤ ((S:ℝ)/m+(S:ℝ)/m)^3*m := by gcongr
      _ = _ := by field_simp;ring
  let a (t : idealSet K J) := ((divs K (represented K J t)).card:ℝ)^2
  calc
    _ ≤ ∑ t ∈ U,a t*(8*(S:ℝ)^3/(m:ℝ)^2) := sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (each t ht) (sq_nonneg _))
    _ = (∑ t ∈ U,a t)*(8*(S:ℝ)^3/(m:ℝ)^2) := (sum_mul ..).symm
    _ ≤ (C*S^3*((Nat.log 2 S:ℝ)+1)^P)*(8*(S:ℝ)^3/(m:ℝ)^2) := mul_le_mul_of_nonneg_right (mom S s4 z₁ zh U b₁) (by positivity)
    _ = _ := by ring

#print axioms cube_moment
#print axioms weighted_cross
end ThreeCubesResearch.HBMTranslatedCrossMoment
