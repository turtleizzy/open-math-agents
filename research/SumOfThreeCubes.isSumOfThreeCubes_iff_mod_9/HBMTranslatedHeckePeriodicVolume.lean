import HBMTranslatedHeckeShiftedLattice

/-! A compact Lipschitz cubic test against any periodic coefficient has
its volume times the exact finite mean, with an error linear in the period. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePeriodicVolume
open MeasureTheory Set Finset HBMTranslatedPrimitiveTriples HBMTranslatedHeckeCompactLattice
  HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeRiemannGrid HBMTranslatedHeckeRiemannCells
  HBMTranslatedSmallCRT
open scoped Classical NNReal

def tiles (q : ℕ) [NeZero q] : ((Fin 3→ZMod q)×Vec)≃Vec := Equiv.ofBijective
  (fun p => sample q p.2 p.1) ⟨fun ⟨r,z⟩ ⟨s,y⟩ h => by
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (sample_inj q (a₁:=(z,r)) (a₂:=(y,s)) h)
    rfl,fun z => ⟨(residue q z,fun i => z i/(q:ℤ)),by
      ext i;change (q:ℤ)*(z i/q)+((z i:ZMod q).val:ℤ)=z i
      rw [ZMod.val_intCast,Int.mul_ediv_add_emod]⟩⟩

theorem volume (q : ℕ) [NeZero q] (w : (Fin 3→ZMod q)→ℂ) (un : ∀ r,‖w r‖≤1)
    (F : Space→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F)
    (support : ∀ u,F u≠0 → ∀ i,-1≤u i ∧ u i≤1) {R : ℝ} (qr : (q:ℝ)≤R) :
    ‖(∑' z : Vec,w (residue q z)*F (scaled R z))-
      (∑ r,w r)*(((R/(q:ℝ))^3:ℝ):ℂ)*(∫ x,F x)‖ ≤343*(L:ℝ)*q*R^2 := by
  have qp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have rp:=qp.trans_le qr
  let Y:=R/q
  have y1 : 1≤Y := (one_le_div qp).2 qr
  let G (z : Vec):=w (residue q z)*F (scaled R z)
  let A (r : Fin 3→ZMod q):=∑' z : Vec,F (scaled R (sample q z r))
  let V:ℂ:=((Y^3:ℝ):ℂ)*(∫ x,F x)
  have sum : Summable G := by
    apply summable_of_ne_finset_zero (s:=centers ⌈R⌉₊)
    intro z off;by_contra nz;apply off;apply Fintype.mem_piFinset.2;intro i
    have bounds:=support _ (right_ne_zero_of_mul nz) i
    change -1≤(z i:ℝ)/R ∧ (z i:ℝ)/R≤1 at bounds
    apply Finset.mem_Icc.2
    have l : -(⌈R⌉₊:ℝ)≤z i := by linarith [(le_div_iff₀ rp).1 bounds.1,Nat.le_ceil R]
    have h : (z i:ℝ)≤(⌈R⌉₊:ℝ) := by linarith [(div_le_iff₀ rp).1 bounds.2,Nat.le_ceil R]
    exact ⟨by exact_mod_cast l,by exact_mod_cast h⟩
  have binned : (∑' z : Vec,G z)=∑ r,w r*A r := by
    have tr : Summable (fun v => G (tiles q v)) := (tiles q).summable_iff.2 sum
    rw [←(tiles q).tsum_eq G,tr.tsum_prod,tsum_fintype]
    apply sum_congr rfl;intro r _
    simp only [A,←tsum_mul_left];apply tsum_congr;intro z
    change w (residue q (sample q z r))*_=_
    rw [sample_residue];rfl
  have single (r : Fin 3→ZMod q) : ‖A r-V‖≤343*(L:ℝ)*Y^2 := by
    let u : Space:=fun i => ((r i).val:ℝ)/q
    have uz (i : Fin 3) : 0≤u i := by dsimp [u];positivity
    have u1 (i : Fin 3) : u i<1 := by apply (div_lt_one qp).2;exact_mod_cast ZMod.val_lt (r i)
    have shift (z : Vec) : scaled R (sample q z r)=fun i => ((z i:ℝ)+u i)/Y := by
      ext i;dsimp [scaled,sample,Y,u];push_cast;field_simp
    dsimp only [A,V];simp_rw [shift]
    simpa only [Complex.real_smul] using HBMTranslatedHeckeShiftedLattice.shifted F lip support y1 u uz u1
  change ‖(∑' z : Vec,G z)-(∑ r,w r)*_*(∫ x,F x)‖≤_
  rw [binned,mul_assoc,Finset.sum_mul,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r,‖w r*(A r-V)‖ := by simp only [mul_sub];exact norm_sum_le _ _
    _ ≤ ∑ _r : Fin 3→ZMod q,343*(L:ℝ)*Y^2 := by
      apply sum_le_sum;intro r _;rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (un r) (norm_nonneg _)).trans (by simpa using single r)
    _ = _ := by simp [Y,Fintype.card_pi];field_simp

#print axioms volume
end ThreeCubesResearch.HBMTranslatedHeckePeriodicVolume
