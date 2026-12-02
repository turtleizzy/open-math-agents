import HBMTranslatedHeckeSmoothBlocks

/-! Power-saving finite-character cancellation for the full lattice
of any cubic ideal class against a compactly supported Lipschitz test. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeCompactLattice
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT HBMTranslatedHeckeSmoothBlocks Finset
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def centers (m : ℕ) : Finset Vec :=
  Fintype.piFinset (fun _ : Fin 3 => Icc (-(m:ℤ)) m)

theorem card_centers (m : ℕ) : (centers m).card=(2*m+1)^3 := by
  simp [centers,Int.card_Icc];omega

theorem sample_inj (q : ℕ) [NeZero q] :
    Function.Injective (fun b : Vec×(Fin 3→ZMod q) => sample q b.1 b.2) := by
  rintro ⟨z,r⟩ ⟨w,s⟩ eq
  have hs := congrArg (residue q) eq
  change residue q (sample q z r)=residue q (sample q w s) at hs
  rw [sample_residue,sample_residue] at hs
  subst s;congr 1;funext i
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne q : (q:ℤ)≠0)
  exact add_right_cancel (congrFun eq i)

theorem tile_representative (q m : ℕ) [NeZero q] (v : Vec)
    (bounds : ∀ i,-((q:ℤ)*m)≤v i ∧ v i≤(q:ℤ)*m) :
    ∃ z∈centers m,∃ r,sample q z r=v := by
  let r := residue q v
  let z (i : Fin 3) := v i/(q:ℤ)
  have repr (i : Fin 3) : (q:ℤ)*z i+(r i).val=v i := by
    change (q:ℤ)*(v i/q)+((v i:ZMod q).val:ℤ)=v i
    rw [ZMod.val_intCast,Int.mul_ediv_add_emod]
  refine ⟨z,Fintype.mem_piFinset.2 ?_,r,funext repr⟩
  intro i
  have qn : (0:ℤ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have lb : (0:ℤ)≤(r i).val := by positivity
  have ub : ((r i).val:ℤ)<q := by exact_mod_cast ZMod.val_lt (r i)
  have hi := bounds i
  apply mem_Icc.2
  constructor
  · by_contra! h;have h' : z i≤ -(m:ℤ)-1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h' qn.le,repr i]
  · by_contra! h;have h' : (m:ℤ)+1≤z i := by omega
    nlinarith [mul_le_mul_of_nonneg_left h' qn.le,repr i]

theorem compact (q m : ℕ) [NeZero q] (mp : 0 < m) (e : J.val≃ₗ[ℤ]Vec) (α : idealSet K J)
    (cop : (represented K J α).val⊔Ideal.span {(q:𝓞 K)}=⊤)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nontrivial : χ≠1)
    (F : (Fin 3→ℝ)→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F)
    (support : ∀ u,F u≠0 → ∀ i,-1≤u i ∧ u i≤1) :
    ‖∑' v : Vec,χ (HBMTranslatedHeckeResidueGrid.grid q e α cop (residue q v))*F (scaled ((q:ℝ)*(m:ℝ)) v)‖≤27*(q:ℝ)^3*(m:ℝ)^2*(L:ℝ) := by
  let Y : ℝ := (q:ℝ)*m
  have qr : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have mr : (0:ℝ) < m := by exact_mod_cast mp
  have yp : 0<Y := mul_pos qr mr
  let f (v : Vec) := χ (HBMTranslatedHeckeResidueGrid.grid q e α cop (residue q v))*F (scaled Y v)
  let U := centers m
  let S := (U ×ˢ univ).image (fun b : Vec×(Fin 3→ZMod q) => sample q b.1 b.2)
  have zero (v) (out : v∉S) : f v=0 := by
    by_contra bad
    have fv : F (scaled Y v)≠0 := right_ne_zero_of_mul bad
    have b (i : Fin 3) : -((q:ℤ)*m)≤v i ∧ v i≤(q:ℤ)*m := by
      have raw := support _ fv i
      change -1≤(v i:ℝ)/Y ∧ (v i:ℝ)/Y≤1 at raw
      have l := (le_div_iff₀ yp).1 raw.1
      have h := (div_le_iff₀ yp).1 raw.2
      dsimp [Y] at l h;rw [neg_one_mul] at l;rw [one_mul] at h
      exact ⟨by exact_mod_cast l,by exact_mod_cast h⟩
    obtain ⟨z,hz,r,eq⟩ := tile_representative q m v b
    apply out
    exact mem_image.2 ⟨(z,r),mem_product.2 ⟨hz,mem_univ _⟩,eq⟩
  change ‖∑' v : Vec,f v‖≤_
  rw [tsum_eq_sum zero,show S=(U ×ˢ univ).image (fun b : Vec×(Fin 3→ZMod q) => sample q b.1 b.2) from rfl,
    sum_image (sample_inj q).injOn,sum_product]
  have eq (v : Vec) : f v=χ (scalar _ α cop (e.symm v))*F (scaled Y v) := by
    rw [←HBMTranslatedHeckeResidueGrid.evaluate q e α cop (e.symm v),e.apply_symm_apply]
  simp_rw [eq]
  apply (complete_blocks q e α cop χ nontrivial U yp F lip).trans
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast mp
  have c : ((centers m).card:ℝ)≤(3*(m:ℝ))^3 := by
    rw [card_centers];push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have p := mul_le_mul_of_nonneg_right c (show 0≤(q:ℝ)^3*(L:ℝ)*(q/Y) by positivity)
  change ((centers m).card:ℝ)*(q:ℝ)^3*L*(q/Y)≤_
  calc
    _ ≤ (3*(m:ℝ))^3*((q:ℝ)^3*L*(q/Y)) := by linear_combination p
    _ = _ := by dsimp [Y];field_simp;ring

#print axioms compact
end ThreeCubesResearch.HBMTranslatedHeckeCompactLattice
