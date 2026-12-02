import HBMTranslatedIdealBoxFibers
import HBMTranslatedShortIdealDivisor

/-! The local divisor-square moment in Heath-Brown and Moroz 2002 Lemma 6.3,
on every translated cube of a cubic ideal lattice where the norms are
polynomially bounded in the side. All ideal classes are included. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLocalIdealMoment
open Finset NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedIdealRefinement
  HBMTranslatedPrimitiveTriples HBMTranslatedLowClassEnergy
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

theorem local_bound {S k T : ℕ} (tp : 0<T) (ts : T^2≤S) (J : NZ K)
    (e : J.val ≃ₗ[ℤ] Vec) (z : Vec) (U : Finset (idealSet K J))
    (box : ∀ t∈U,∀ i,z i≤coordinates e t i ∧ coordinates e t i<z i+S)
    (sz : ∀ t∈U,norm K (represented K J t)≤T^k) :
    (∑ t ∈ U,((divs K (represented K J t)).card:ℝ)^2)≤
    4^(k+1)*(8*(S:ℝ)^3)*HBMTranslatedAllIdealMoments.harmonic K S (2*(k+1)) := by
  classical
  let L := below K S
  let wt (A : NZ K) := ((divs K A).card:ℝ)^(2*(k+1))
  let R (t : idealSet K J) := represented K J t
  have each (t) (ht : t∈U) : ((divs K (R t)).card:ℝ)^2≤
      4^(k+1)*∑ A ∈ L,if A.val∣(R t).val then wt A else 0 := by
    let F := (divs K (R t)).filter fun A => norm K A≤T^2
    have h : ((divs K (R t)).card:ℝ)^2≤4^(k+1)*∑ A ∈ F,wt A := by
      dsimp only [F,wt]
      exact_mod_cast HBMTranslatedShortIdealDivisor.short_sum K tp k (R t) (sz t ht)
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro A hA
      obtain ⟨d,s⟩ := mem_filter.1 hA
      exact mem_filter.2 ⟨(mem_below A).2 (s.trans ts),(mem_divs K _ _).1 d⟩
    · intro _ _ _;dsimp only [wt];positivity
  have slice (A : NZ K) (ha : A∈L) :
      (∑ t ∈ U,if A.val∣(R t).val then wt A else 0)≤8*(S:ℝ)^3*(wt A/norm K A) := by
    have fixed := HBMTranslatedIdealBoxFibers.density A J ((mem_below A).1 ha) e z U box
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right fixed (show 0≤wt A by dsimp only [wt];positivity)).trans_eq
    ring
  calc
    _ ≤ ∑ t ∈ U,4^(k+1)*∑ A ∈ L,if A.val∣(R t).val then wt A else 0 := sum_le_sum each
    _ = 4^(k+1)*∑ A ∈ L,∑ t ∈ U,if A.val∣(R t).val then wt A else 0 := by rw [←mul_sum,sum_comm]
    _ ≤ 4^(k+1)*∑ A ∈ L,8*(S:ℝ)^3*(wt A/norm K A) := mul_le_mul_of_nonneg_left (sum_le_sum slice) (by positivity)
    _ = _ := by rw [←mul_sum];change _=4^(k+1)*(8*(S:ℝ)^3)*(∑ I ∈ L,wt I/norm K I);ring

theorem square_moment (K : Type*) [Field K] [NumberField K] : ∃ C : ℝ,0≤C ∧
    ∀ (A S : ℕ) (_s : 4≤S) (J : NZ K) (e : J.val ≃ₗ[ℤ] Vec) (z : Vec) (U : Finset (idealSet K J))
    (_box : ∀ t∈U,∀ i,z i≤coordinates e t i ∧ coordinates e t i<z i+S)
    (_sz : ∀ t∈U,norm K (represented K J t)≤S^A),
    (∑ t ∈ U,((divs K (represented K J t)).card:ℝ)^2)≤
      (4:ℝ)^(4*A+1)*(8*(S:ℝ)^3)*(C*((Nat.log 2 S:ℝ)+1))^(2^(2*(4*A+1))) := by
  obtain ⟨C,cp,mom⟩ := HBMTranslatedAllIdealMoments.moments K
  refine ⟨C,cp,?_⟩
  intro A S s4 J e z U box sz
  let T := Nat.sqrt S
  have t2 : 2≤T := Nat.le_sqrt'.2 s4
  have sT : S≤T^4 := by
    have h := Nat.lt_succ_sqrt' S
    change S<(T+1)^2 at h
    have p : T+1≤T^2 := by nlinarith only [Nat.mul_le_mul_right T t2,t2]
    exact h.le.trans ((Nat.pow_le_pow_left p 2).trans_eq (by ring))
  have fits (t) (ht : t∈U) : norm K (represented K J t)≤T^(4*A) :=
    (sz t ht).trans ((Nat.pow_le_pow_left sT A).trans_eq (pow_mul _ _ _).symm)
  have b := local_bound (show 0<T by omega) (Nat.sqrt_le' S) J e z U box fits
  exact b.trans (mul_le_mul_of_nonneg_left (mom S _) (by positivity))

#print axioms square_moment
end ThreeCubesResearch.HBMTranslatedLocalIdealMoment
