import HBMTranslatedHeckeCompactLattice

/-! Uniform cancellation for an arbitrary real generator scale and
every nonprincipal finite character, without alignment of scale and
modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGeneratorSaving
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeCompactLattice
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem saving (q : ℕ) [NeZero q] (Y : ℝ) (qy : (q:ℝ)≤Y) (e : J.val≃ₗ[ℤ]Vec)
    (α : idealSet K J) (cop : (represented K J α).val⊔Ideal.span {(q:𝓞 K)}=⊤)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nontrivial : χ≠1)
    (F : (Fin 3→ℝ)→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F)
    (support : ∀ u,F u≠0 → ∀ i,-1≤u i ∧ u i≤1) :
    ‖∑' v : Vec,χ (HBMTranslatedHeckeResidueGrid.grid q e α cop (HBMTranslatedSmallCRT.residue q v))*F (scaled Y v)‖≤216*(L:ℝ)*(q:ℝ)*Y^2 := by
  have qp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have yp := qp.trans_le qy
  let m := ⌈Y/q⌉₊
  have lo : Y/q≤(m:ℝ) := Nat.le_ceil _
  have hi : (m:ℝ)<Y/q+1 := Nat.ceil_lt_add_one (div_nonneg yp.le qp.le)
  have mr : (0:ℝ) < m := (div_pos yp qp).trans_le lo
  have low : Y≤(q:ℝ)*m := by simpa [mul_comm] using (div_le_iff₀ qp).1 lo
  have high : (q:ℝ)*m≤2*Y := by
    have h := (lt_div_iff₀ qp).1 (show (m:ℝ)-1<Y/q by linarith)
    nlinarith
  let k := (q:ℝ)*m/Y
  have k1 : 1≤k := (one_le_div yp).2 low
  have k2 : k≤2 := (div_le_iff₀ yp).2 high
  have kn : 0≤k := by linarith
  let G (u : Fin 3→ℝ) := F (k • u)
  have gl : LipschitzWith (L*‖k‖₊) G := lip.comp (lipschitzWith_smul k)
  have gs (u) (ne : G u≠0) (i) : -1≤u i ∧ u i≤1 := by
    have s := support (k • u) ne i
    change -1≤k*u i ∧ k*u i≤1 at s
    constructor
    · by_contra! h;nlinarith [mul_lt_mul_of_pos_left h (show 0<k by linarith)]
    · by_contra! h;nlinarith [mul_lt_mul_of_pos_left h (show 0<k by linarith)]
  have b := compact q m (by exact_mod_cast mr) e α cop χ nontrivial G gl gs
  have ev (v : Vec) : G (scaled ((q:ℝ)*m) v)=F (scaled Y v) := by
    apply congrArg F;funext i;change k*((v i:ℝ)/((q:ℝ)*m))=(v i:ℝ)/Y
    dsimp [k];field_simp
  simp_rw [ev] at b
  apply b.trans
  rw [NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg kn]
  calc
    27*(q:ℝ)^3*m^2*((L:ℝ)*k)≤27*(q:ℝ)*((q:ℝ)*m)^2*((L:ℝ)*2) := by
      have w := mul_le_mul_of_nonneg_left k2 (show 0≤27*(q:ℝ)^3*m^2*(L:ℝ) by positivity)
      nlinarith
    _ ≤ 27*(q:ℝ)*(2*Y)^2*((L:ℝ)*2) := by
      gcongr
    _ = _ := by ring

#print axioms saving
end ThreeCubesResearch.HBMTranslatedHeckeGeneratorSaving
