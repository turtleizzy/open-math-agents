import HBMTranslatedHeckeStripBounds

/-! Polynomial growth of genuine continued Hecke Euler products on a
fixed vertical strip, with linear dependence on the rational modulus.
These are inputs to a conductor-uniform local zero count. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeStripGrowth
open NumberField NumberField.Units Complex Finset HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeTentMellin HBMTranslatedHeckeClassContinuation
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeStripBounds HBMTranslatedPrimitiveTriples
open scoped Classical nonZeroDivisors NNReal
variable {K : Type*} [Field K] [NumberField K]

theorem individual (J : NZ K) (a : NZ K→ℂ) {B : ℝ} (bp : 0≤B)
    (h : ∀ Y : ℝ,0<Y → ‖count J a Y‖≤B*Y^2) (s : ℂ) (lo : 3/4 ≤ s.re) (hi : s.re≤2) :
    ‖continuation J a s‖≤B*(144*Real.exp 4*(norm K J:ℝ)^2)*‖s‖^2 := by
  let N : ℝ := norm K J
  let z := -3*s
  have np : 1≤N := by change (1:ℝ)≤norm K J;exact_mod_cast positive J
  have op : (0:ℝ)<N := zero_lt_one.trans_le np
  have nfac : 1≤N^2*‖(norm K J:ℂ)^(-s)‖ := by
    rw [Complex.norm_natCast_cpow_of_pos (positive J),Complex.neg_re]
    change 1≤N^2*N^(-s.re)
    rw [show N^2=N^(2:ℝ) by norm_num,←Real.rpow_add op]
    exact Real.one_le_rpow np (by linarith)
  have zr : z.re ≤ -2 := by dsimp [z];simp;linarith
  have nk := multiplier_bound z zr
  have pf : (0:ℝ)<‖(norm K J:ℂ)^(-s)*factor z‖ := norm_pos_iff.2 (den_ne J (by linarith))
  have mm := mellin_bound J a bp h s lo hi
  change ‖mellin (count J a) z/((norm K J:ℂ)^(-s)*factor z)‖≤_
  rw [norm_div]
  apply (div_le_iff₀ pf).2
  apply mm.trans
  have one : 1≤(N^2*‖(norm K J:ℂ)^(-s)‖)*(4*‖factor z‖*‖z‖^2) := one_le_mul_of_one_le_of_one_le nfac nk
  have zn : ‖z‖=3*‖s‖ := by dsimp [z];rw [norm_mul,norm_neg];norm_num
  have m := mul_le_mul_of_nonneg_left one (show 0≤B*(4*Real.exp 4) by positivity)
  rw [mul_one,zn] at m
  rw [norm_mul]
  change _≤B*(144*Real.exp 4*N^2)*‖s‖^2*_
  apply m.trans_eq
  ring

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B : ℝ,1≤B ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : ∀ i,0≤t i ∧ t i<1) (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (s : ℂ),3/4 ≤ s.re → s.re≤2 → ‖global (modulus (K:=K) q).val ν s‖≤B*q*‖s‖^2 := by
  obtain ⟨C,cp,b⟩ := HBMTranslatedHeckeAllScaleBound.all_scales deg
  let e (J : NZ K) := (basis deg J).some
  let A (c : ClassGroup (𝓞 K)) := C (anchor c) (e (anchor c))*(144*Real.exp 4*(norm K (anchor c):ℝ)^2)
  refine ⟨max 1 (∑ c,A c),le_max_left _ _,?_⟩
  intro q inst ql χ nc t ν ht r s lo hi
  rw [global]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ c,A c*(q*‖s‖^2) := by
      apply sum_le_sum;intro c _
      have h := individual (anchor c) _ (mul_nonneg (cp _ _) (Nat.cast_nonneg q))
        (b (anchor c) (e _) q ql χ nc t ν ht r) s lo hi
      apply h.trans_eq
      dsimp only [A];ring
    _ = (∑ c,A c)*(q*‖s‖^2) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by rw [mul_assoc (max 1 _)];gcongr;exact le_max_right _ _

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeStripGrowth
