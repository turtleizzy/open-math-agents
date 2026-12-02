import HBMTranslatedHeckeArchReach

/-! Every fixed residue class of generator coordinates approximates every
open set of real directions after positive scaling. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeArchGridApprox
open NumberField NumberField.Units Complex Set Metric Filter HBMTranslatedIdealCounting HBMTranslatedSmallCRT
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeRiemannCells
  HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeLogOscillation
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem mesh (q : ℕ) [NeZero q] (r : Fin 3→ZMod q) (u : Space) {ε : ℝ} (ep : 0<ε) :
    ∃ (n : ℕ) (z : Vec),0<n ∧ residue q z=r ∧ dist (scaled n z) u<ε := by
  have qp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨n,ng⟩:=exists_nat_gt ((q:ℝ)/ε)
  have np : (0:ℝ)<n := (div_pos qp ep).trans ng
  let v (i : Fin 3):=⌊(n:ℝ)*u i/q⌋
  let z:=sample q v r
  refine ⟨n,z,by exact_mod_cast np,sample_residue _ _ _,?_⟩
  have h : dist (scaled n z) u≤(q:ℝ)/n := by
    apply (dist_pi_le_iff (div_nonneg qp.le np.le)).2
    intro i
    have lo : (v i:ℝ)*q≤n*u i := (le_div_iff₀ qp).1 (Int.floor_le _)
    have hi : (n:ℝ)*u i<((v i:ℝ)+1)*q := (div_lt_iff₀ qp).1 (Int.lt_floor_add_one _)
    have a : (0:ℝ)≤(r i).val := by positivity
    have b : ((r i).val:ℝ)<q := by exact_mod_cast ZMod.val_lt (r i)
    rw [Real.dist_eq];apply abs_le.2
    change -((q:ℝ)/n)≤(((((q:ℤ)*v i)+(r i).val):ℤ):ℝ)/n-u i ∧
      (((((q:ℤ)*v i)+(r i).val):ℤ):ℝ)/n-u i≤(q:ℝ)/n
    push_cast
    constructor
    · apply (le_of_mul_le_mul_right (a:=(n:ℝ)) _ np)
      field_simp;linarith
    · apply (le_of_mul_le_mul_right (a:=(n:ℝ)) _ np)
      field_simp;linarith
  exact h.trans_lt ((div_lt_iff₀ np).2 (by linarith [(div_lt_iff₀ ep).1 ng]))

theorem meet (q : ℕ) [NeZero q] (r : Fin 3→ZMod q) (u : Space) {O : Set Space} (around : O∈𝓝 u) :
    ∃ (n : ℕ) (z : Vec),0<n ∧ residue q z=r ∧ scaled n z∈O := by
  obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.1 around
  obtain ⟨n,z,np,rq,d⟩:=mesh q r u ep
  exact ⟨n,z,np,rq,ball d⟩

#print axioms meet
end ThreeCubesResearch.HBMTranslatedHeckeArchGridApprox
