import HBMTranslatedHeckePrimeAngles

/-! Two-dimensional angular equidistribution on the actual prime-ideal
annulus, relative to its genuine zero-mode count, uniformly in both
centers, both Fourier indices and the finite character. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrimeLocalization
open NumberField NumberField.Units Finset AddCircle HBMTranslatedIdealCounting
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePositivity
  HBMTranslatedHeckePrimeAngles HBMTranslatedHeckeSharpDegreeOne HBMTranslatedHeckeVonMangoldt
  HBMTranslatedHeckeJointHarmonics HBMTranslatedHeckePositiveLift HBMTranslatedHeckeIntegerHarmonics
  HBMTranslatedTriangularPhase HBMTranslatedAngularTruncation
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem phase_add (j : ℤ) (x y : ℝ) : fourier j ((x+y:ℝ):AddCircle (1:ℝ))=
    fourier j (x:AddCircle (1:ℝ))*fourier j (y:AddCircle (1:ℝ)) := by
  simp only [fourier_apply,QuotientAddGroup.mk_add,smul_add,toCircle_add,Circle.coe_mul]

theorem center {ι : Type*} (U : Finset ι) (w : ι→ℂ) (a b : ι→ℝ) (A B : ℝ) (j k : ℤ) :
    HBMTranslatedHeckeAngular.coefficient U w (fun v => a v+A) (fun v => b v+B) j k=
      fourier j (A:AddCircle (1:ℝ))*fourier k (B:AddCircle (1:ℝ))*
        HBMTranslatedHeckeAngular.coefficient U w a b j k := by
  unfold HBMTranslatedHeckeAngular.coefficient
  simp only [phase_add,mul_sum]
  apply sum_congr rfl;intro v _;ring

theorem normalized_bound {i l : Fin (rank K)} (il : i≠l) {j k : ℤ} {M : ℕ}
    (jm : j∈modes M) (km : k∈modes M) (t : Fin (rank K)→ℝ) (base : ∀ a,0≤t a ∧ t a<1) :
    ‖t+integer (axis i j+axis l k)‖≤M+1 := by
  have jm' : -(M:ℝ)≤j ∧ (j:ℝ)≤M := by exact_mod_cast (Finset.mem_Icc.1 jm)
  have km' : -(M:ℝ)≤k ∧ (k:ℝ)≤M := by exact_mod_cast (Finset.mem_Icc.1 km)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro a
  rw [Real.norm_eq_abs];apply abs_le.2
  obtain ⟨h0,h1⟩:=base a
  simp only [integer,axis,Pi.add_apply]
  by_cases hi : a=i <;> by_cases hl : a=l
  · exact (il (hi.symm.trans hl)).elim
  · subst a;simp [il];constructor <;> linarith [jm'.1,jm'.2]
  · subst a;simp [Ne.symm il];constructor <;> linarith [km'.1,km'.2]
  · simp [hi,hl];constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) M]

set_option maxHeartbeats 140000 in
theorem localized (deg : Module.finrank ℚ K=3) (i l : Fin (rank K)) (il : i≠l) :
    ∃ ψ φ : Char K,∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧
    ∀ (q : ℕ) [NeZero q] (_ : 1<q) (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
    (t : Fin (rank K)→ℝ) (_ : ∀ a,0≤t a ∧ t a<1) (ν : Char K) (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
    (H Z A C δ : ℝ) (M : ℕ),H₀≤H → (q:ℝ)*(2+M)≤Real.exp H →
    Real.exp (H^2)≤Z → Z≤2*Real.exp (H^2) → 0<δ → δ≤1/2 → 0<M →
    let X:=Real.exp (H^2)
    let a:=imprimitive (modulus (K:=K) q).val ν
    let U:=annulus K X Z
    ‖(∑ v∈U,coefficient a v*(tent δ (angle ψ v+A):ℂ)*(tent δ (angle φ v+C):ℂ))-
      (δ:ℂ)^2*(prime a Z-prime a X)‖≤B*Real.exp (H^2-c*H)+
      4/(δ*Real.pi^2*M)*(∑ v∈U,‖coefficient a v‖) := by
  obtain ⟨ψ,φ,p⟩:=coherent (K:=K) i l
  obtain ⟨B,c,H₀,bp,cp,h0,all⟩:=HBMTranslatedHeckeFullSharpAnnulus.nonreal deg
  refine ⟨ψ,φ,B,c,H₀,bp,cp,h0,?_⟩
  intro q inst ql χ t base ν r H Z A C δ M hh level lo hi dp half mp X a U
  apply HBMTranslatedHeckeAngular.localized _ _ _ _ dp half mp _ (by positivity)
  intro j jm k km
  rw [center,spectrum _ _ _ _ _ _ lo]
  by_cases jk : j=0 ∧ k=0
  · obtain ⟨rfl,rfl⟩:=jk
    simp [a,X];positivity
  · rw [if_neg jk,sub_zero,norm_mul,norm_mul]
    simp only [fourier_apply,Circle.norm_coe,one_mul]
    let f : Fin (rank K)→ℤ :=axis (K:=K) i j+axis (K:=K) l k
    let μ : Char K:=ν/(ψ^j*φ^k)
    have hs : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ (t+integer f) μ := supplied (K:=K) f (ψ^j*φ^k) (p j k) (modulus (K:=K) q) χ t ν r
    have nz:=HBMTranslatedHeckeIntegralModePNT.shifted_nonzero (K:=K) (k:=f) base (nonzero (K:=K) il jk)
    have nc:=HBMTranslatedHeckeAngularPrincipalCriterion.nonreal deg q ql χ _ nz _ hs
    apply all q ql χ _ μ hs nc H Z hh _ lo hi
    apply le_trans _ level;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    linarith [normalized_bound (K:=K) il jm km t base]

#print axioms localized
end ThreeCubesResearch.HBMTranslatedHeckePrimeLocalization
