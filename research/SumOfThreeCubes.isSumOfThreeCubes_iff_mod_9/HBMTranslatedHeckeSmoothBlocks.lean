import HBMTranslatedHeckeResidueGrid

/-! A nonprincipal finite Hecke character tested on cubic generator
lattice blocks gains one power of the mesh against a Lipschitz weight.
The finite character uses the actual residue scalar for the ideal J. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSmoothBlocks
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedHeckeRough HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT
  HBMTranslatedHeckeResidueGrid Finset
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def sample (q : ℕ) (z : Vec) (r : Fin 3→ZMod q) : Vec :=
  fun i => (q:ℤ)*z i+(r i).val

def scaled (Y : ℝ) (v : Vec) : Fin 3→ℝ := fun i => (v i:ℝ)/Y

theorem sample_residue (q : ℕ) [NeZero q] (z : Vec) (r : Fin 3→ZMod q) :
    residue q (sample q z r)=r := by
  funext i;simp [residue,sample]

theorem mesh (q : ℕ) [NeZero q] {Y : ℝ} (yp : 0<Y) (z : Vec) (r : Fin 3→ZMod q) :
    dist (scaled Y (sample q z r)) (scaled Y (sample q z 0)) ≤(q:ℝ)/Y := by
  apply (dist_pi_le_iff (div_nonneg (Nat.cast_nonneg _) yp.le)).2
  intro i
  simp only [Real.dist_eq,scaled,sample,Int.cast_add,Int.cast_mul,Int.cast_natCast,Pi.zero_apply,
    ZMod.val_zero,Nat.cast_zero,add_zero,←sub_div,add_sub_cancel_left,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (r i).val : (0:ℝ)≤(r i).val),abs_of_pos yp]
  apply div_le_div_of_nonneg_right _ yp.le
  exact_mod_cast (ZMod.val_lt (r i)).le

theorem complete_blocks (q : ℕ) [NeZero q] (e : J.val≃ₗ[ℤ]Vec) (α : idealSet K J)
    (cop : (represented K J α).val⊔Ideal.span {(q:𝓞 K)}=⊤)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nontrivial : χ≠1)
    (U : Finset Vec) {Y : ℝ} (yp : 0<Y) (F : (Fin 3→ℝ)→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F) :
    ‖∑ z∈U,∑ r : Fin 3→ZMod q,χ (scalar _ α cop (e.symm (sample q z r)))*
      F (scaled Y (sample q z r))‖≤(U.card:ℝ)*(q:ℝ)^3*L*((q:ℝ)/Y) := by
  let w (r : Fin 3→ZMod q) := χ (grid q e α cop r)
  have eq (z r) : χ (scalar _ α cop (e.symm (sample q z r)))=w r := by
    rw [←evaluate q e α cop,LinearEquiv.apply_symm_apply,sample_residue]
  simp_rw [eq]
  have zero : ∑ r,w r=0 := zero_sum q e α cop χ nontrivial
  have one (z : Vec) : ‖∑ r,w r*F (scaled Y (sample q z r))‖≤(q:ℝ)^3*(L*((q:ℝ)/Y)) := by
    let a := F (scaled Y (sample q z 0))
    have sub : (∑ r,w r*F (scaled Y (sample q z r)))=∑ r,w r*(F (scaled Y (sample q z r))-a) := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,zero,zero_mul,sub_zero]
    rw [sub]
    calc
      _ ≤ ∑ r : Fin 3→ZMod q,‖w r*(F (scaled Y (sample q z r))-a)‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin 3→ZMod q,(L:ℝ)*((q:ℝ)/Y) := by
        apply sum_le_sum;intro r _
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _) (unit_bound q e α cop χ r) |>.trans
        rw [←dist_eq_norm]
        exact (lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (mesh q yp z r) L.coe_nonneg)
      _ = _ := by simp [Fintype.card_fun]
  calc
    _ ≤ ∑ z∈U,‖∑ r,w r*F (scaled Y (sample q z r))‖ := norm_sum_le _ _
    _ ≤ ∑ _z∈U,(q:ℝ)^3*(L*((q:ℝ)/Y)) := sum_le_sum (fun z _ => one z)
    _ = _ := by simp;ring

#print axioms complete_blocks
end ThreeCubesResearch.HBMTranslatedHeckeSmoothBlocks
