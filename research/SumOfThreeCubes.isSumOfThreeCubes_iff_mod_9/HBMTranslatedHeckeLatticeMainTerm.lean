import HBMTranslatedHeckeRiemannGrid

/-! Cubic lattice counts against a compact Lipschitz test have an
explicit volume term and quadratic error, with no character restriction. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLatticeMainTerm
open MeasureTheory Set Finset HBMTranslatedPrimitiveTriples HBMTranslatedHeckeCompactLattice
  HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeRiemannGrid HBMTranslatedHeckeRiemannCells
open scoped Classical NNReal

theorem main (F : Space→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F)
    (support : ∀ u,F u≠0 → ∀ i,-1≤u i ∧ u i≤1) {R : ℝ} (r1 : 1≤R) :
    ‖(∑' z : Vec,F (scaled R z))-(R^3:ℝ) • (∫ x,F x)‖ ≤ 125*(L:ℝ)*R^2 := by
  let m:=⌈R⌉₊
  let h:=R⁻¹
  let node (z : Vec) : Space:=fun i => z i
  have rp:=zero_lt_one.trans_le r1
  have hp : 0<h := inv_pos.2 rp
  have rm : R ≤ m := Nat.le_ceil _
  have mu : (m:ℝ)≤R+1 := (Nat.ceil_lt_add_one rp.le).le
  have inside (z : Vec) : node z∈cell z := HBMTranslatedHeckeRiemannCells.mem.2 (fun _ => ⟨le_rfl,by dsimp [node];linarith⟩)
  have bound (x : Space) (nx : F (h • x)≠0) (i : Fin 3) : |x i|≤R := by
    have uu := abs_le.2 (support _ nx i)
    change |R⁻¹*x i|≤1 at uu
    rw [abs_mul,abs_of_pos hp,inv_mul_eq_div] at uu
    exact (div_le_one rp).1 uu
  have st (z : Vec) : scaled R z=h • node z := by
    ext i;dsimp [scaled,node,h];ring
  have all := compact_grid m node inside F lip hp (fun x nx i => (bound x nx i).trans rm)
  have exact_sum : (∑' z : Vec,F (scaled R z))=∑ z∈centers m,F (h • node z) := by
    simp_rw [st]
    apply tsum_eq_sum
    intro z off;by_contra non;apply off;apply Fintype.mem_piFinset.2;intro i
    have abs:=abs_le.1 ((bound (node z) non i).trans rm)
    dsimp only [node] at abs
    apply Finset.mem_Icc.2
    exact ⟨by exact_mod_cast abs.1,by exact_mod_cast abs.2⟩
  calc
    _ = ‖(∑ z∈centers m,F (h • node z))-((h^3)⁻¹:ℝ) • (∫ x,F x)‖ := by rw [exact_sum];simp [h]
    _ ≤ _ := all
    _ ≤ 125*(L:ℝ)*R^2 := by
      push_cast
      have mm : 2*(m:ℝ)+1≤5*R := by linarith
      have cb := pow_le_pow_left₀ (show 0≤2*(m:ℝ)+1 by positivity) mm 3
      apply (mul_le_mul_of_nonneg_right cb (show 0≤(L:ℝ)*h by positivity)).trans_eq
      dsimp [h];field_simp;ring

#print axioms main
end ThreeCubesResearch.HBMTranslatedHeckeLatticeMainTerm
