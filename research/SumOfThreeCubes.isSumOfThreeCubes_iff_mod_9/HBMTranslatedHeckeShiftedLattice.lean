import HBMTranslatedHeckeRiemannGrid

/-! Cubic lattice volume on every translate, with an explicit bound uniform in the translate. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeShiftedLattice
open MeasureTheory Set Finset HBMTranslatedPrimitiveTriples HBMTranslatedHeckeCompactLattice
  HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeRiemannGrid HBMTranslatedHeckeRiemannCells
open scoped Classical NNReal

theorem shifted (F : Space→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F)
    (support : ∀ u,F u≠0 → ∀ i,-1≤u i ∧ u i≤1) {R : ℝ} (r1 : 1≤R)
    (u : Space) (u0 : ∀ i,0≤u i) (u1 : ∀ i,u i<1) :
    ‖(∑' z : Vec,F (fun i => ((z i:ℝ)+u i)/R))-(R^3:ℝ) • (∫ x,F x)‖ ≤ 343*(L:ℝ)*R^2 := by
  let m:=⌈R⌉₊+1
  let h:=R⁻¹
  let node (z : Vec) : Space:=fun i => (z i:ℝ)+u i
  have rp:=zero_lt_one.trans_le r1
  have hp : 0<h := inv_pos.2 rp
  have rm : R+1 ≤ m := by dsimp [m];push_cast;linarith [Nat.le_ceil R]
  have mu : (m:ℝ)≤R+2 := by dsimp [m];push_cast;linarith [Nat.ceil_lt_add_one rp.le]
  have inside (z : Vec) : node z∈cell z := HBMTranslatedHeckeRiemannCells.mem.2 (fun i => ⟨by dsimp [node];linarith [u0 i],by dsimp [node];linarith [u1 i]⟩)
  have bound (x : Space) (nx : F (h • x)≠0) (i : Fin 3) : |x i|≤R := by
    have uu := abs_le.2 (support _ nx i)
    change |R⁻¹*x i|≤1 at uu
    rw [abs_mul,abs_of_pos hp,inv_mul_eq_div] at uu
    exact (div_le_one rp).1 uu
  have st (z : Vec) : (fun i => ((z i:ℝ)+u i)/R)=h • node z := by
    ext i;dsimp [scaled,node,h];ring
  have all := compact_grid m node inside F lip hp (fun x nx i => (bound x nx i).trans (by linarith))
  have exact_sum : (∑' z : Vec,F (fun i => ((z i:ℝ)+u i)/R))=∑ z∈centers m,F (h • node z) := by
    simp_rw [st]
    apply tsum_eq_sum
    intro z off;by_contra non;apply off;apply Fintype.mem_piFinset.2;intro i
    have abs:=abs_le.1 (bound (node z) non i)
    dsimp only [node] at abs
    apply Finset.mem_Icc.2
    have l : -(m:ℝ)≤z i := by linarith [abs.1,u1 i]
    have v : (z i:ℝ)≤ m := by linarith [abs.2,u0 i]
    exact ⟨by exact_mod_cast l,by exact_mod_cast v⟩
  calc
    _ = ‖(∑ z∈centers m,F (h • node z))-((h^3)⁻¹:ℝ) • (∫ x,F x)‖ := by rw [exact_sum];simp [h]
    _ ≤ _ := all
    _ ≤ 343*(L:ℝ)*R^2 := by
      push_cast
      have mm : 2*(m:ℝ)+1≤7*R := by linarith
      have cb := pow_le_pow_left₀ (show 0≤2*(m:ℝ)+1 by positivity) mm 3
      apply (mul_le_mul_of_nonneg_right cb (show 0≤(L:ℝ)*h by positivity)).trans_eq
      dsimp [h];field_simp;ring

#print axioms shifted
end ThreeCubesResearch.HBMTranslatedHeckeShiftedLattice
