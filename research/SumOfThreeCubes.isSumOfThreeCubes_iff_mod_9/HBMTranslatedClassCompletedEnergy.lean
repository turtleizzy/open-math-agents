import HBMTranslatedFactorPairsEnergy
import HBMTranslatedLowClassEnergy

/-! The finite bound for the complete right side of HBM 2004 (5.3), with
the actual ideal generator, both integer moduli, primitive restriction,
translated cube, and full frequency range. Cancellation of g in small
residue classes is the explicit analytic hypothesis (4.4). -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedClassCompletedEnergy
open Finset NumberField NumberField.Units NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone HBMTranslatedIdealCounting HBMTranslatedIdealRefinement
  HBMTranslatedClassRepresentatives HBMTranslatedFareyCluster HBMTranslatedIntegerCube
  HBMTranslatedFrequencyReduction HBMTranslatedHighDenominator HBMTranslatedPrimitiveTriples
  HBMTranslatedSmallCRT HBMTranslatedCompletedEnergy HBMTranslatedFactorPairsEnergy HBMTranslatedLowClassEnergy
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def classPairs (c : ℕ) (D : Finset (ℕ×ℕ)) (e : J.val ≃ₗ[ℤ] Vec)
    (U : Finset (idealSet K J)) (g : idealSet K J→ℂ) : ℝ :=
  ∑ p ∈ D,(1:ℝ)/(p.1*p.2:ℕ)^2*∑ b ∈ residues (c*(p.1*p.2)),
    ‖∑ t ∈ U.filter (fun t => Primitive (represented K J t)),g t*ip (c*(p.1*p.2),b) (coordinates e t)‖^2

def lowBudget (D u H : ℕ) (E Z : ℝ) :=
  (D:ℝ)*(2^u:ℝ)^3*(8*E)+Real.sqrt (6912*(H:ℝ)^3/D)*Real.sqrt Z

theorem from_residue {S c N B u v D H : ℕ} [NeZero S] (cp : 0<c) (np : 0<N) (dp : 2≤D)
    (uv : u≤v) (upper : c*B<2^(v+1)) (A : Finset (ℕ×ℕ)) (valid : ∀ p∈A,N<p.1*p.2 ∧ p.1*p.2≤B)
    (e : J.val ≃ₗ[ℤ] Vec) (z : Vec) (U : Finset (idealSet K J))
    (box : ∀ t∈U,∀ i,z i≤coordinates e t i ∧ coordinates e t i<z i+S)
    (height : ∀ t∈U,∀ i,(coordinates e t i).natAbs≤H)
    (g : idealSet K J→ℂ) (Z : ℝ) (moment : (∑ t ∈ U,‖g t‖^2)≤Z) (E : ℝ) (ep : 0≤E)
    (cancel : ∀ l : ℕ,1<l → l≤2^u*D → ∀ b : Fin 3→ZMod l,
      ‖∑ t ∈ U.filter (fun t => residue l (coordinates e t)=b),g t‖≤E) :
    classPairs c A e U g ≤ prefactor c N B*(2^u:ℝ)^4*(lowBudget D u H E Z)^2+
      (prefactor c N B*(1+2*Real.pi)^6*Z)*largeBudget u v S := by
  classical
  let f := coordinates e
  have inj : Function.Injective f := e.injective.comp (generator_injective K J)
  let F := U.filter (fun t => Primitive (represented K J t))
  let W := F.image f
  let a := Function.extend f g (fun _ => 0)
  have ext (t) : a (f t)=g t := inj.extend_apply ..
  have bW (w) (hw : w∈W) : ∀ i,z i≤w i ∧ w i<z i+S := by
    obtain ⟨t,ht,rfl⟩ := mem_image.1 hw
    exact box _ (mem_filter.1 ht).1
  have eq (r : Row) : (∑ w ∈ W,a w*ip r w) = ∑ t ∈ F,g t*ip r (f t) := by
    simp only [W,sum_image inj.injOn,ext]
  have initial : classPairs c A e U g=pairEnergy c A W a := by
    unfold classPairs pairEnergy
    simp only [eq,F,f]
  have energy := comparison (c:=c) A valid W a
  have bounds (w) (hw : w∈rows c N B) : (reduce (frequency c w)).1<2^(v+1) := by
    have h := (mem_rows c N B w).1 hw
    have d := den_dvd (frequency c w)
    exact ((Nat.le_of_dvd (Nat.mul_pos cp (np.trans h.1)) d).trans (Nat.mul_le_mul_left c h.2.1)).trans_lt upper
  have mass : (∑ w ∈ W,‖a w‖^2)≤Z := by
    simp only [W,sum_image inj.injOn,ext]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans moment
  have c0 : 0≤prefactor c N B := by dsimp [prefactor];have := HBMTranslatedReducedWeight.harmonic_nonneg (c*B);positivity
  have c1 : 0≤largeBudget u v S := by dsimp [largeBudget];positivity
  have low (r : Row) (rp : 0<r.1) (ru : r.1≤2^u) (_rr : ∀ i,r.2 i<r.1) :
      ‖∑ w ∈ W,a w*ip r w‖≤lowBudget D u H E Z := by
    let : NeZero r.1 := ⟨rp.ne'⟩
    have small (l) (lp : 0<l) (lb : l≤r.1*D) :=
      modulus_one U f g (m2:=dp.trans (Nat.le_mul_of_pos_left D (Nat.pow_pos (by decide : 0<2)))) ep cancel
        l lp (lb.trans (Nat.mul_le_mul_right D ru))
    have localbound := HBMTranslatedLowClassEnergy.low e (show 0<D by omega) U height g (chi r.2)
      (fun b => (chi_unit r.2 b).le) (8*E) (by positivity) small
    rw [eq]
    have ie (t) : ip r (f t)=chi r.2 (residue r.1 (coordinates e t)) := ip_residue ..
    simp_rw [ie,mul_comm (g _)]
    apply localbound.trans
    apply add_le_add
    · gcongr;exact_mod_cast ru
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt moment) (Real.sqrt_nonneg _)
  rw [initial]
  apply energy.trans ((complete uv cp np B (rows c N B) (fun w hw => (mem_rows c N B w).1 hw)
    bounds z W bW a _ low).trans _)
  apply add_le_add le_rfl
  gcongr
/-- The field constant in the complete estimate is independent of the class,
moduli, cube, and coefficient array. Only the small-modulus cancellation of
the unfiltered coefficients remains an analytic input in this estimate. -/
theorem class_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ,0≤C ∧ ∀ (J : NZ K) {S c N B u v D H : ℕ} [NeZero S]
    (_cp : 0<c) (_np : 0<N) (_dp : 2≤D) (_uv : u≤v) (_upper : c*B<2^(v+1))
    (A : Finset (ℕ×ℕ)) (_valid : ∀ p∈A,N<p.1*p.2 ∧ p.1*p.2≤B)
    (e : J.val ≃ₗ[ℤ] Vec) (z : Vec) (U : Finset (idealSet K J))
    (_box : ∀ t∈U,∀ i,z i≤coordinates e t i ∧ coordinates e t i<z i+S)
    (_height : ∀ t∈U,∀ i,(coordinates e t i).natAbs≤H)
    (g : idealSet K J→ℂ) (E : ℝ) (_ep : 0≤E)
    (_cancel : ∀ l : ℕ,1<l → l≤2^u*D → ∀ b : Fin 3→ZMod l,
      ‖∑ t ∈ U.filter (fun t => residue l (coordinates e t)=b),g t‖≤E)
    (V : ℕ) (L : ℝ) (_lp : 0≤L)
    (_size : ∀ t∈U,g t≠0 → norm K (represented K J t)≤V)
    (_weight : ∀ t∈U,g t≠0 → ‖g t‖≤L*(divs K (represented K J t)).card),
    let Z := (torsionOrder K:ℝ)*L^2*(C*V*((Nat.log 2 V:ℝ)+1)^3)
    classPairs c A e U g ≤ prefactor c N B*(2^u:ℝ)^4*(lowBudget D u H E Z)^2+
      (prefactor c N B*(1+2*Real.pi)^6*Z)*largeBudget u v S := by
  classical
  obtain ⟨C,hc,cone⟩ := HBMTranslatedClassEnergy.cone_moment K
  refine ⟨C,hc,?_⟩
  intro J S c N B u v D H inst cp np dp uv upper A valid e z U box height g E ep can V L lp sz wt
  have moment := cone J V L lp (fun x : U => g x.val) (fun x : U => x.val)
    (fun _ _ _ _ h => Subtype.ext h) (fun x => sz x.val x.property)
    (fun x => wt x.val x.property)
  rw [sum_coe_sort U (fun t => ‖g t‖^2)] at moment
  exact from_residue cp np dp uv upper A valid e z U box height g _ moment E ep can

#print axioms class_bound
#print axioms from_residue
end ThreeCubesResearch.HBMTranslatedClassCompletedEnergy
