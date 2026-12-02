import HBMTranslatedHeckePolynomialWidth

/-! A power-width zero-free region for every nonquadratic ray twist in
a cubic number field. Its width is uniform in q, the full unbounded
unit-frequency vector, and vertical height. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeEffectiveWidth
open NumberField NumberField.Units Complex Filter Set Metric HBMTranslatedIdealCounting
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift HBMTranslatedHeckePositivity
  HBMTranslatedHeckePoleBound HBMTranslatedHeckePolynomialWidth
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K]

theorem zero_free (deg : Module.finrank ℚ K=3) :
    ∃ κ : ℝ,0<κ ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ^2≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (β y : ℝ),1-κ/(parameter q t y)^5≤β → global (modulus (K:=K) q).val ν ((β:ℂ)+I*y)≠0 := by
  obtain ⟨B,bp,bound⟩ := HBMTranslatedHeckeFrequencyGrowth.uniform deg
  let A := dedekindZeta_residue K+1
  have maj : dedekindZeta_residue K<A := by dsimp [A];linarith
  have ap : 0<A := (dedekindZeta_residue_pos K).trans maj
  obtain ⟨b,bl,pole⟩ := (nhdsGT_basis (1:ℝ)).mem_iff.1 (residue_majorant K maj)
  obtain ⟨κ,kp,num⟩ := constants A B (b-1) ap (zero_lt_one.trans_le bp) (sub_pos.2 bl)
  refine ⟨κ,kp,?_⟩
  intro q inst ql χ nq t ν r β y leq
  let Q := (modulus (K:=K) q).val
  let f := global Q ν
  have nc : χ≠1 := by intro h;apply nq;simp [h]
  by_cases bh : 1<β
  · rw [euler deg _ ν _ (by simpa using bh)]
    exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q ν) (s:=((β:ℂ)+I*y)) (by simpa using bh)).2
  intro fz
  let P := parameter q t y
  let η := κ/P^5
  obtain ⟨ep,es,eb,small⟩ := num P (parameter_pos ql t y)
  have lo : 1-η≤β := leq
  let x := 1+η
  have x1 : 1<x := by dsimp [x];linarith
  have x2 : x≤2 := by dsimp [x];linarith
  have cap (z : ℂ) (lz : 3/4 ≤ z.re) (hz : z.re≤2) (nz : ‖z‖≤2+|y|) : ‖f z‖≤B*P := by
    apply (bound q ql χ nc t ν r z lz hz).trans
    dsimp only [P,parameter]
    calc
      _ ≤ B*(q:ℝ)*(1+‖t‖)*(2+|y|)^2 := by gcongr
      _ = _ := by ring
  have mp : 0≤B*P := mul_nonneg (zero_le_one.trans bp) (zero_le_one.trans (parameter_pos ql t y))
  have hL := repulsion (f:=f) ep es lo (le_of_not_gt bh) fz (holomorphic deg q ql χ nc t ν r) cap mp
  let U := ‖productValue (imprimitive Q 1) x‖
  let L := ‖productValue (imprimitive Q ν) (x+I*y)‖
  let T := ‖productValue (imprimitive Q (ν^2)) (x+2*I*y)‖
  have ub : U≤A/η := by
    have xb : x∈Ioo 1 b := ⟨x1,by dsimp [x];linarith⟩
    have h := pole xb _ (omitted_norm Q 1) (x:ℂ) rfl
    apply (le_div_iff₀ ep).2
    change (x-1)*U≤A at h
    rwa [show x-1=η by dsimp [x];ring,mul_comm] at h
  have lb : L≤16*B*P*η := by
    change ‖global Q ν (x+I*y)‖≤16*(B*P)*η at hL
    rw [euler deg _ _ _ (by simpa using x1)] at hL
    exact hL.trans_eq (by ring)
  have tb : T≤8*B*P := by
    let z := (x:ℂ)+2*I*y
    have re : z.re=x := by simp [z]
    have sz : ‖z‖≤2*(2+|y|) := by
      have h := norm_add_le (x:ℂ) (2*I*y)
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,Complex.norm_ofNat,
        abs_of_nonneg (zero_le_one.trans x1.le)] at h
      dsimp only [z];linarith
    let v (i : Fin (rank K)) := 2*t i
    have vn : ‖v‖=2*‖t‖ := by
      change ‖(2:ℝ) • t‖=2*‖t‖;rw [norm_smul];norm_num
    have h := bound q ql (χ^2) nq v (ν^2) (square (modulus q) χ t ν r) z (by rw [re];linarith) (re ▸ x2)
    rw [euler deg _ _ _ (re ▸ x1),vn] at h
    apply h.trans
    dsimp only [P,parameter]
    calc
      _ ≤ B*q*(2*(1+‖t‖))*(2*(2+|y|))^2 := by gcongr;linarith [norm_nonneg t]
      _ = _ := by ring
  have h := product_three Q ν x1 y
  rw [norm_mul,norm_mul,norm_pow,norm_pow] at h
  change 1≤U^3*L^4*T at h
  apply (not_lt_of_ge h)
  apply lt_of_le_of_lt _ small
  gcongr

#print axioms zero_free
end ThreeCubesResearch.HBMTranslatedHeckeEffectiveWidth
