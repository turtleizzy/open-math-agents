import CubicHarmonicRoughRows
import CubicHarmonicSelection

/-! Deleting all nonprimitive and nonsquarefree rough values costs the existing
determinant-spacing estimate, uniformly on any subset of the natural box. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicRoughDeletion
open Finset PrimeDenominatorForms SquarefreeBonferroni CubicHarmonicRoughRows
  SquarefreeCubicSieveBounds SquarefreeCubicGrid SquarefreeCubicParameters
open scoped Classical

def removed (a b c d : ℤ) (X Y M : ℕ) :=
  (CubicHarmonicSelection.squares a b c d 1 0 0 X Y M).image (point 1 0 0 X)

theorem cost {a b c d : ℤ} {X Y M : ℕ} (xp : 0<X) (yp : 0<Y)
    (classes : ∀ p : ℕ,p.Prime → Y<p → ∃S:Finset (ZMod (p^2)), S.card≤3 ∧ Slopes a b c d p S) :
    (removed a b c d X Y M).card≤3*M+4*(8*X^2/Y) := by
  exact card_image_le.trans (by simpa using
    (@CubicHarmonicSelection.high_squares a b c d 1 0 0 X Y M yp (by decide) (by decide) xp classes))

theorem clean {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {X Y M : ℕ} (xp : 0<X) (small : 2*X≤M)
    (height : (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*(2*X)^3≤M^2)
    {z : ℕ×ℕ} (box : z∈SquarefreeCubicSpacing.box X) (rough : Rough a b c d Y z)
    (outside : z∉removed a b c d X Y M) :
    z.1.Coprime z.2 ∧ val a b c d z≠0 ∧ Squarefree (val a b c d z).natAbs := by
  obtain ⟨hu,hv⟩ := mem_product.mp box
  let i := z.1-X
  let j := z.2-X
  have ui : coord 1 0 X i=z.1 := by dsimp [i,coord];have := (mem_Ico.mp hu).1;omega
  have vj : coord 1 0 X j=z.2 := by dsimp [j,coord];have := (mem_Ico.mp hv).1;omega
  have hg : (i,j)∈grid X := mem_product.mpr ⟨mem_range.mpr (by dsimp [i];have := mem_Ico.mp hu;omega),mem_range.mpr (by dsimp [j];have := mem_Ico.mp hv;omega)⟩
  have same : point 1 0 0 X (i,j)=z := Prod.ext ui vj
  have avoid (p) (prime:p.Prime) (lo:Y<p) (up:p≤M) : (i,j)∉badAt a b c d 1 0 0 X p := by
    intro h
    exact outside (mem_image.mpr ⟨_,CubicHarmonicSelection.square_mem prime lo up _ h,same⟩)
  have unit (p) (pr:p.Prime) (le:p≤Y) : ¬(p:ℤ)∣form a b c d z.1 z.2 :=
    rough p ((mem_pool p Y).mpr ⟨pr,le⟩)
  have prim (p) (pr:p.Prime) (le:p≤Y) : ¬(p∣coord 1 0 X i ∧ p∣coord 1 0 X j) := by
    rw [ui,vj]; rintro ⟨pu,pv⟩;exact unit p pr le (common_dvd pu pv _ _ _ _)
  obtain ⟨cp,nz,free⟩ := @SquarefreeCubicSieve.good_beyond_cutoff a b c d Y 1 0 0 X M xp (by decide) (by decide) ha irr
    (by simpa using small) (by simpa using height) (i,j) hg avoid prim
  change (coord 1 0 X i).Coprime (coord 1 0 X j) at cp
  change form a b c d (coord 1 0 X i) (coord 1 0 X j)≠0 at nz
  change ∀p:ℕ,p.Prime → Y<p → ¬p^2∣(form a b c d (coord 1 0 X i) (coord 1 0 X j)).natAbs at free
  rw [ui,vj] at cp nz free
  refine ⟨cp,nz,Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p pr dv
  rw [←pow_two] at dv
  by_cases l:p≤Y
  · exact unit p pr l (Int.natCast_dvd.mpr ((dvd_pow_self p (by decide : 2≠0)).trans dv))
  · exact free p pr (by omega) dv

#print axioms clean
end ThreeCubesResearch.CubicHarmonicRoughDeletion
