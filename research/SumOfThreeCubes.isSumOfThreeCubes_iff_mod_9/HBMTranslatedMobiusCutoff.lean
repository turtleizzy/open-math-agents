import HBMTranslatedWeightedCrossTail
import HBMTranslatedWideCutoff
import HBMTranslatedLowClassEnergy

/-! The untruncated tail of the two original rational divisors, at genuine
class generators and with the same enlarged cutoff accepted by the Fourier
estimate. This gives every fixed logarithmic saving on the Type II scale. -/
noncomputable section
set_option maxHeartbeats 1700000
namespace ThreeCubesResearch.HBMTranslatedMobiusCutoff
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedNormalPlane
  HBMTranslatedIdealCounting HBMTranslatedIdealRefinement HBMTranslatedClassRepresentatives
  HBMTranslatedLowClassEnergy HBMTranslatedWeightedCrossTail HBMTranslatedPolylogParameters Filter
open scoped Matrix Classical

theorem scale {X V τ C L : ℝ} {D W : ℕ} (xp : 0<X) (vp : 0<V) (cp : 0≤C)
    (wide : HBMTranslatedWideCutoff.cutoff X V τ≤D) (size : (W:ℝ)^3≤C*V) :
    16848*L^2*(W:ℝ)^6*X^(τ/96)/D ≤ 16848*C^2*L^2*X*V/X^(τ/96) := by
  have a := Real.rpow_pos_of_pos xp (τ/96)
  have b := Real.rpow_pos_of_pos xp (τ/48)
  have d : V*X^(τ/48)/X≤D := (le_add_of_nonneg_right (Real.rpow_nonneg vp.le _)).trans wide
  have dp : 0<(D:ℝ) := (div_pos (mul_pos vp b) xp).trans_le d
  have ww : (W:ℝ)^6≤(C*V)^2 := by simpa only [←pow_mul] using pow_le_pow_left₀ (by positivity) size 2
  have pow2 : (X^(τ/96))^2=X^(τ/48) := by rw [←Real.rpow_mul_natCast xp.le];congr 1;ring
  calc
    _ ≤ 16848*L^2*(C*V)^2*X^(τ/96)/D := by gcongr
    _ ≤ 16848*L^2*(C*V)^2*X^(τ/96)/(V*X^(τ/48)/X) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) d
    _ = _ := by rw [←pow2];field_simp <;> ring

/-- The row map may be any injective integral chart, including a nonsingular
fixed integral coordinate transformation of the ordinary class coordinates.
The coefficient may depend arbitrarily on both original rational moduli. -/
theorem source (K : Type*) [Field K] [NumberField K] {A : ℝ} (ap : 0≤A) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop,∀ (J : NZ K) (f : idealSet K J→Vec) (_inj : Function.Injective f)
    (T : Finset (ℕ×ℕ)) (P : Finset (idealSet K J×idealSet K J)) (W D : ℕ) (L C V : ℝ)
    (_lp : 0≤L) (_cp : 0≤C) (_vp : 0<V) (_size : (W:ℝ)^3≤C*V)
    (_wide : HBMTranslatedWideCutoff.cutoff X V (tau X)≤D)
    (G : (ℕ×ℕ)→(idealSet K J×idealSet K J)→ℂ)
    (_wt : ∀ t∈T,∀ p∈P,‖G t p‖≤L^2*(divs K (represented K J p.1)).card*(divs K (represented K J p.2)).card)
    (_support : ∀ t∈T,∀ p∈P,G t p≠0 → t.1*t.2∣sz (f p.1,f p.2) ∧ D≤t.1*t.2)
    (_non : ∀ p∈P,f p.1 ⨯₃ f p.2≠0) (_ht : ∀ p∈P,mag (f p.1)≤W ∧ mag (f p.2)≤W)
    (_bound : 2*(W:ℝ)^2≤X^A)
    (_norms : ∀ p∈P,(norm K (represented K J p.1):ℝ)≤X^A ∧ (norm K (represented K J p.2):ℝ)≤X^A),
    (∑ t∈T,∑ p∈P,‖G t p‖) ≤ 16848*C^2*L^2*X*V/(Real.log X)^k := by
  filter_upwards [weighted K ap (by norm_num : (0:ℝ)<1/96),
    HBMTranslatedWideCutoff.absorbs k,eventually_gt_atTop (1:ℝ)] with X bound absorb x1
  intro J f inj T P W D L C V lp cp vp size wide G wt supp nz ht lim norms
  let g (p : idealSet K J×idealSet K J) := (f p.1,f p.2)
  have gi : Function.Injective g := fun p q eq => Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
  let U := P.image g
  let I : Vec→NZ K := Function.extend f (represented K J) (fun _ => 1)
  let b (t : ℕ×ℕ) : (Vec×Vec)→ℂ := Function.extend g (G t) (fun _ => 0)
  have irep (s) : I (f s)=represented K J s := inj.extend_apply ..
  have brep (t s) : b t (g s)=G t s := gi.extend_apply ..
  have xp := zero_lt_one.trans x1
  have dp : 0<D := by
    have xpow := Real.rpow_pos_of_pos xp (tau X/48)
    have vpow := Real.rpow_pos_of_pos vp (1/6:ℝ)
    have cut : 0<HBMTranslatedWideCutoff.cutoff X V (tau X) := by dsimp only [HBMTranslatedWideCutoff.cutoff];positivity
    exact_mod_cast cut.trans_le wide
  have finite := bound T U I W D dp L lp b
    (by intro t ht u hu;obtain ⟨p,hp,rfl⟩ := mem_image.1 hu
        simpa only [brep,g,irep] using wt t ht p hp)
    (by intro t ht u hu;obtain ⟨p,hp,rfl⟩ := mem_image.1 hu
        simpa only [brep,g] using supp t ht p hp)
    (by intro u hu;obtain ⟨p,hp,rfl⟩ := mem_image.1 hu;exact nz p hp)
    (by intro u hu;obtain ⟨p,hp,rfl⟩ := mem_image.1 hu;exact ht p hp) lim
    (by intro u hu;obtain ⟨p,hp,rfl⟩ := mem_image.1 hu
        simpa only [g,irep] using norms p hp)
  have ex : (1/96:ℝ)/(Real.log (Real.log X))^(1/6:ℝ)=tau X/96 := by dsimp only [tau];ring
  simp only [U,sum_image gi.injOn,brep,ex] at finite
  exact (finite.trans (scale xp vp cp wide size)).trans (div_le_div_of_nonneg_left (by positivity) (pow_pos (Real.log_pos x1) _) absorb)

#print axioms source
#print axioms scale
end ThreeCubesResearch.HBMTranslatedMobiusCutoff
