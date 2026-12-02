import HBMTranslatedHeckeRadialNorm
import HBMTranslatedHeckeAngularSaving

/-! Uniform power saving for the exact norm-annulus and unit partition
on the whole ideal lattice, for every nonprincipal finite character
and every archimedean frequency. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRadialSaving
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeEmbeddingChart
  HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass
  HBMTranslatedHeckeRadialBody HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeAngularSaving Finset
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem homogeneous (e : J.val ≃ₗ[ℤ]Vec) (w : InfinitePlace K) (D : ℝ) (u : Fin 3→ℝ) :
    form e w (D • u)=(D:ℂ)*form e w u := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

theorem body_one (e : J.val ≃ₗ[ℤ]Vec) :
    ∃ (F : (Fin 3→ℝ)→ℂ) (L δ : ℝ≥0) (D : ℝ),0<δ ∧ 1≤D ∧ LipschitzWith L F ∧
      (∀ u,‖F u‖≤1) ∧ (∀ u,F u≠0 → ∀ i,-1≤u i ∧ u i≤1) ∧
      (∀ u,F u≠0 → ∀ w,(δ:ℝ)≤‖form e w u‖) ∧ F 0=0 ∧
      ∀ {Y : ℝ},0<Y → ∀ x : Nonzero J,
        F (scaled (D*Y) (e x.val))=(radial (J:=J) Y (target J x).val*mass J x:ℝ) := by
  obtain ⟨G,L,δ,R,dp,rp,gl,amp,sup,vals⟩ := body e
  let D : ℝ≥0 := max 1 ⟨R,rp.le⟩
  have hd : (1:ℝ)≤D := by exact_mod_cast (le_max_left 1 (⟨R,rp.le⟩:ℝ≥0))
  have rd : R≤D := by exact_mod_cast (le_max_right 1 (⟨R,rp.le⟩:ℝ≥0))
  have pos : (0:ℝ)<D := zero_lt_one.trans_le hd
  let scale : (Fin 3→ℝ) →L[ℝ] (Fin 3→ℝ) := (D:ℝ) • ContinuousLinearMap.id ℝ _
  let F (u : Fin 3→ℝ) : ℂ := G (scale u)
  have cast (u : Fin 3→ℝ) : F u≠0 → G ((D:ℝ) • u)≠0 := fun h nz => h (by change (↑(G ((D:ℝ) • u)):ℂ)=0;rw [nz];norm_num)
  refine ⟨F,L*‖scale‖₊,δ/D,D,div_pos dp (by exact_mod_cast pos),hd,?_,?_,?_,?_,?_,?_⟩
  · have h := Complex.isometry_ofReal.lipschitz.comp (gl.comp scale.lipschitz)
    rw [one_mul] at h;exact h
  · intro u
    change ‖((G (scale u):ℝ):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amp _).1]
    exact (amp _).2
  · intro u nz i
    have h := (norm_le_pi_norm ((D:ℝ) • u) i).trans (sup _ (cast _ nz)).1
    rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos pos] at h
    exact abs_le.1 (by nlinarith [h.trans rd])
  · intro u nz w
    have h := (sup _ (cast _ nz)).2 w
    rw [homogeneous,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos] at h
    exact (div_le_iff₀ pos).2 (by linarith)
  · by_contra nz
    have h := (sup _ (cast 0 nz)).2 (NumberField.Units.dirichletUnitTheorem.w₀ : InfinitePlace K)
    simp [form] at h
    exact (not_le_of_gt (show (0:ℝ)<δ by exact_mod_cast dp)) h
  · intro Y yp x
    have eq : (D:ℝ) • scaled ((D:ℝ)*Y) (e x.val)=scaled Y (e x.val) := by
      ext i;change (D:ℝ)*((e x.val i:ℝ)/((D:ℝ)*Y))=(e x.val i:ℝ)/Y;field_simp
    change ((G ((D:ℝ) • scaled ((D:ℝ)*Y) (e x.val)):ℝ):ℂ)=_
    rw [eq,vals,HBMTranslatedHeckeRadialNorm.evaluate e yp]
    intro w
    rw [value]
    apply div_ne_zero _ (by exact_mod_cast yp.ne')
    apply (map_ne_zero w.embedding).2
    rw [element,e.symm_apply_apply]
    exact_mod_cast x.property

def coefficient (Y : ℝ) (x : J.val) : ℂ :=
  if h : x.val=0 then 0 else (radial (J:=J) Y (target J ⟨x,h⟩).val*mass J ⟨x,h⟩:ℝ)

theorem saving (e : J.val ≃ₗ[ℤ]Vec) :
    ∃ (L δ : ℝ≥0) (D : ℝ),0<δ ∧ 1≤D ∧
    ∀ (q : ℕ) [NeZero q] (Y : ℝ) (_ : (q:ℝ)≤Y) (α : idealSet K J)
      (cop : (represented K J α).val⊔Ideal.span {(q:𝓞 K)}=⊤)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (NumberField.Units.rank K)→ℝ),
    ‖∑' x : J.val,χ (scalar _ α cop x)*coefficient Y x*archValue t (x.val:K)‖≤
      216*((L+(∑ w,‖frequencies K t w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*(D*Y)^2 := by
  obtain ⟨F,L,δ,D,dp,hd,fl,amp,sup,away,zero,vals⟩ := body_one e
  refine ⟨L,δ,D,dp,hd,?_⟩
  intro q inst Y qy α cop χ nχ t
  have yp : 0<Y := (show (0:ℝ)<q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)).trans_le qy
  have h := angular_saving q (D*Y) (qy.trans (by nlinarith)) e α cop χ nχ t F dp fl amp sup away
  apply le_trans (le_of_eq ?_) h
  congr 1;apply tsum_congr;intro x
  congr 2
  by_cases z : x.val=0
  · have xz : x=0 := Subtype.ext z
    subst x
    have zs : scaled (D*Y) (0:Vec)=0 := by ext i;simp [scaled]
    simp [coefficient,zs,zero]
  · rw [coefficient,dif_neg z];exact (vals yp ⟨x,z⟩).symm

#print axioms saving
end ThreeCubesResearch.HBMTranslatedHeckeRadialSaving
