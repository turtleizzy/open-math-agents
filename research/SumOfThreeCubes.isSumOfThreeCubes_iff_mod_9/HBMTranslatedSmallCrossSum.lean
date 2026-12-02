import HBMTranslatedCrossCylinder
import HBMTranslatedClassEnergy

/-! The weighted small-determinant contribution in the first Type II reduction,
from the cylinder estimate and the actual class-generator second moment. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedSmallCrossSum
open Finset HBMTranslatedPrimitiveTriples HBMTranslatedLatticeBox HBMTranslatedCrossCylinder
open scoped Classical

def pairs {A : Type*} (U : Finset A) (P : A→A→Prop) [DecidableRel P] (g : A→ℝ) : ℝ :=
  ∑ x ∈ U,∑ y ∈ U,if P x y then g x*g y else 0

theorem weighted {A : Type*} (U : Finset A) (P : A→A→Prop) [DecidableRel P]
    (g : A→ℝ) (symm : ∀ x∈U,∀ y∈U,P x y ↔ P y x)
    {B : ℝ} (bound : ∀ x∈U,((U.filter (P x)).card:ℝ)≤B) :
    pairs U P g≤B*∑ x ∈ U,(g x)^2 := by
  let w (x y : A) := if P x y then (g x)^2 else 0
  have both : (2:ℝ)*pairs U P g≤∑ x ∈ U,∑ y ∈ U,(w x y+w y x) := by
    dsimp [pairs]
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    by_cases h : P x y
    · simp only [h,(symm x hx y hy).1 h,if_true,w];nlinarith [sq_nonneg (g x-g y)]
    · simp [h,mt (symm x hx y hy).2 h,w]
  have row : (∑ x ∈ U,∑ y ∈ U,w x y)≤B*∑ x ∈ U,(g x)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    dsimp only [w];rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (bound x hx) (sq_nonneg _)
  simp_rw [sum_add_distrib] at both
  rw [sum_comm (s:=U) (t:=U) (f:=fun x y => w y x)] at both
  linarith

/-- Symmetric directed pairs with primitive first rows, separated by the
actual simultaneous archimedean and congruence conditions. The divisor and
square-weight losses are retained explicitly. -/
theorem small_D {A : Type*} (U : Finset A) (f : A→Vec) (inj : Set.InjOn f (U:Set A))
    (P : ℕ→A→A→Prop) [∀ d,DecidableRel (P d)] (g : A→ℝ) (M : ℕ)
    {C W X : ℝ} (c1 : 1≤C) (w1 : 1≤W) (wx : W^2≤X) (dm : (M:ℝ)≤C*W)
    (prim : ∀ x∈U,content (f x)=1)
    (symm : ∀ d∈Icc 1 M,∀ x∈U,∀ y∈U,P d x y ↔ P d y x)
    (geom : ∀ d∈Icc 1 M,∀ x∈U,∃ j : Fin 3,W≤((f x j).natAbs:ℝ) ∧
      ∀ y∈U,P d x y → minors d (f x) (f y) ∧ ((f y j).natAbs:ℝ)≤C*W ∧
        ∀ i,((minor (f x) (f y) j i).natAbs:ℝ)≤C*d*X/W) :
    (∑ d ∈ Icc 1 M,pairs U (P d) g)≤M*(125*C^3*X^2/W^3)*(∑ x ∈ U,(g x)^2) := by
  let B := 125*C^3*X^2/W^3
  have each (d) (hd : d∈Icc 1 M) : pairs U (P d) g≤B*∑ x ∈ U,(g x)^2 := by
    have d0 := (mem_Icc.1 hd).1
    let : NeZero d := ⟨by omega⟩
    apply weighted U (P d) g (symm d hd)
    intro x hx
    obtain ⟨j,jm,cs⟩ := geom d hd x hx
    let T := U.filter (P d x)
    have inju : Set.InjOn f (T:Set A) := inj.mono (by intro z hz;exact (mem_filter.1 hz).1)
    have G (y) (hy : y∈T.image f) : minors d (f x) y ∧ ((y j).natAbs:ℝ)≤C*W ∧
        ∀ i,((minor (f x) y j i).natAbs:ℝ)≤C*d*X/W := by
      obtain ⟨a,ha,rfl⟩ := mem_image.1 hy
      exact cs a (mem_filter.1 ha).1 (mem_filter.1 ha).2
    have h := field_scale (f x) j (prim x hx) c1 w1 wx jm
      ((Nat.cast_le.2 (mem_Icc.1 hd).2).trans dm) (T.image f)
      (fun y hy => (G y hy).1) (fun y hy => (G y hy).2.1) (fun y hy => (G y hy).2.2)
    rwa [card_image_of_injOn inju] at h
  calc
    _ ≤ ∑ _d ∈ Icc 1 M,B*∑ x ∈ U,(g x)^2 := sum_le_sum each
    _ = _ := by simp [B,Nat.card_Icc];ring

open NumberField NumberField.Units NumberField.mixedEmbedding.fundamentalCone HBMTranslatedIdealCounting
  HBMTranslatedIdealRefinement HBMTranslatedClassRepresentatives HBMTranslatedLowClassEnergy

/-- With actual coefficients from a fixed ideal class, the small-determinant
loss is of the required size `X V/Y` times the ideal divisor moment's logs. -/
theorem class_small (K : Type*) [Field K] [NumberField K] :
    ∃ E : ℝ,0≤E ∧ ∀ (J : NZ K) (e : J.val≃ₗ[ℤ]Vec) (U : Finset (idealSet K J))
      (P : ℕ→idealSet K J→idealSet K J→Prop) [∀ d,DecidableRel (P d)] (g : idealSet K J→ℂ) (M N : ℕ)
      {C W X V Y L : ℝ}, 1≤C → 1≤W → W^2≤X → (M:ℝ)≤C*W → 0<V → 0<Y →
      (M:ℝ)≤V/(X*Y) → (N:ℝ)≤2*V → V≤W^3 → 0≤L →
      (∀ t∈U,g t≠0 → norm K (represented K J t)≤N) →
      (∀ t∈U,g t≠0 → ‖g t‖≤L*(divs K (represented K J t)).card) →
      (∀ t∈U,Primitive (represented K J t)) →
      (∀ d∈Icc 1 M,∀ x∈U,∀ y∈U,P d x y ↔ P d y x) →
      (∀ d∈Icc 1 M,∀ x∈U,∃ j : Fin 3,W≤((coordinates e x j).natAbs:ℝ) ∧
       ∀ y∈U,P d x y → minors d (coordinates e x) (coordinates e y) ∧ ((coordinates e y j).natAbs:ℝ)≤C*W ∧
       ∀ i,((minor (coordinates e x) (coordinates e y) j i).natAbs:ℝ)≤C*d*X/W) →
      (∑ d ∈ Icc 1 M,pairs U (P d) (fun t => ‖g t‖))≤
        250*C^3*(torsionOrder K:ℝ)*L^2*E*((Nat.log 2 N:ℝ)+1)^3*(X*V/Y) := by
  obtain ⟨E,ep,moment⟩ := HBMTranslatedClassEnergy.cone_moment K
  refine ⟨E,ep,?_⟩
  intro J e U P inst g M N C W X V Y L c1 w1 wx dm vp yp mmax nmax vw lp sz wt prim symm geom
  have wp := zero_lt_one.trans_le w1
  have xp := (sq_pos_of_pos wp).trans_le wx
  have cm := moment J N L lp (fun t : U => g t.val) (fun t : U => t.val)
    (fun _ _ _ _ h => Subtype.ext h) (fun t => sz t.val t.property) (fun t => wt t.val t.property)
  rw [sum_coe_sort U (fun t => ‖g t‖^2)] at cm
  apply (small_D U (coordinates e) (e.injective.comp (generator_injective K J)).injOn P _ M c1 w1 wx dm
    (fun t ht => (primitive_iff e t).1 (prim t ht)) symm geom).trans
  have sc : 125*C^3*X^2/W^3≤125*C^3*X^2/V := div_le_div_of_nonneg_left (by positivity) vp vw
  calc
    _ ≤ (V/(X*Y))*(125*C^3*X^2/V)*((torsionOrder K:ℝ)*L^2*(E*(2*V)*((Nat.log 2 N:ℝ)+1)^3)) := by
      have mass := cm.trans (show (torsionOrder K:ℝ)*L^2*(E*N*((Nat.log 2 N:ℝ)+1)^3)≤(torsionOrder K:ℝ)*L^2*(E*(2*V)*((Nat.log 2 N:ℝ)+1)^3) by gcongr)
      exact mul_le_mul (mul_le_mul mmax sc (by positivity) (by positivity)) mass (sum_nonneg (fun t _ => sq_nonneg _)) (by positivity)
    _ = _ := by field_simp;ring

#print axioms class_small
#print axioms small_D
end ThreeCubesResearch.HBMTranslatedSmallCrossSum
