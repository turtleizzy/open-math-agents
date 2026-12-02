import SquarefreeCubicSieve
import SquarefreeSieveFiniteBound
import SquarefreeSieveLayers

/-! Removing common factors and large prime squares from a rough-value census. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset PrimeDenominatorForms SquarefreeCubicGrid SquarefreeCubicSpacing SquarefreeCubicSieveBounds
  SquarefreeCubicDensities SquarefreeCubicParameters SquarefreeCubicSieve

theorem beyond_slopes (a b c d : ℤ) (ha:a≠0) (irr:Irreducible (polynomial a b c d)) :
    ∃K:ℕ,∀p:ℕ,p.Prime → K<p → ∃S:Finset (ZMod (p^2)), S.card≤3 ∧ Slopes a b c d p S := by
  obtain ⟨E,ne,rows⟩ := SquarefreeCubicLocalRoots.good_slopes ha irr
  refine ⟨E.natAbs,?_⟩;intro p hp pk
  have : Fact p.Prime := ⟨hp⟩
  have miss : ¬(p:ℤ)∣E := fun dv => (Nat.not_le_of_gt pk) (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natCast_dvd.mp dv))
  obtain ⟨S,h,coord⟩ := rows p miss
  exact ⟨S,h,fun u v h dv => by simpa using (coord u v (Nat.isCoprime_iff_coprime.mpr h) dv).2⟩

theorem extract_pair (a b c d : ℤ) (ha:a≠0) (irr:Irreducible (polynomial a b c d))
    (X Y Pmax : ℕ) (hx:0<X) (hy:0<Y) (hP:2*X≤Pmax)
    (hP₂ : (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*(2*X)^3≤Pmax^2)
    (sl : ∀p:ℕ,p.Prime → Y<p → ∃S:Finset (ZMod (p^2)), S.card≤3 ∧ Slopes a b c d p S)
    (many : 3*Pmax+4*(8*X^2/Y)<(survivors a b c d X (pool Y)).card) :
    ∃u v:ℕ,u∈Ico X (2*X) ∧ v∈Ico X (2*X) ∧ u.Coprime v ∧ form a b c d u v≠0 ∧
      Squarefree (form a b c d u v).natAbs ∧ ∀p:ℕ,p.Prime → p≤Y → ¬(p:ℤ)∣form a b c d u v := by
  classical
  let event (k : ℕ) := if (k+1).Prime then badAt a b c d 1 0 0 X (k+1) else ∅
  let bad := (Ico Y Pmax).biUnion event
  have cardBad : bad.card≤3*Pmax+4*(8*X^2/Y) := by
    apply (card_biUnion_le).trans
    have per (k) (hk:k∈Ico Y Pmax) : (event k).card ≤ 3+4*(8*X^2/(k+1)^2) := by
      by_cases p : (k+1).Prime
      · obtain ⟨S,hS,rows⟩ := sl _ p (by have := (mem_Ico.mp hk).1;omega)
        simpa [event,p] using (@large a b c d 1 0 0 X (k+1) p (by decide) (by decide) hx S hS rows)
      · simp [event,p]
    refine (sum_le_sum per).trans ?_
    rw [sum_add_distrib,←mul_sum]
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact Nat.add_le_add (by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      (Nat.mul_le_mul_left _ (sum_inv_sq _ _ _ hy))
  let vals := survivors a b c d X (pool Y)
  have nex : ¬vals⊆bad.image (point 1 0 0 X) :=
    fun sub => (Nat.not_le_of_gt many) (((card_le_card sub).trans card_image_le).trans cardBad)
  obtain ⟨z,hz,not_bad⟩ := not_subset.mp nex
  have inBox := (mem_filter.mp hz).1
  obtain ⟨hu,hv⟩ := mem_product.mp inBox
  let i := z.1-X
  let j := z.2-X
  have ui : coord 1 0 X i=z.1 := by dsimp [i,coord];have := (mem_Ico.mp hu).1;omega
  have vj : coord 1 0 X j=z.2 := by dsimp [j,coord];have := (mem_Ico.mp hv).1;omega
  have hg : (i,j)∈grid X := mem_product.mpr ⟨mem_range.mpr (by dsimp [i];have := mem_Ico.mp hu;omega),mem_range.mpr (by dsimp [j];have := mem_Ico.mp hv;omega)⟩
  have same : point 1 0 0 X (i,j)=z := Prod.ext ui vj
  have avoid (p) (prime:p.Prime) (lo:Y<p) (up:p≤Pmax) : (i,j)∉badAt a b c d 1 0 0 X p := by
    intro h;apply not_bad;apply mem_image.mpr ⟨(i,j),?_,same⟩
    apply mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    simpa only [event,show p-1+1=p by omega,if_pos prime] using h
  have unit (p) (pr:p.Prime) (le:p≤Y) : ¬(p:ℤ)∣form a b c d z.1 z.2 := by
    have h := (mem_filter.mp hz).2 p ((mem_pool p Y).mpr ⟨pr,le⟩)
    intro dv
    have yes : actualHit a b c d z p=true := by
      apply decide_eq_true;exact dv
    rw [yes] at h;contradiction
  have prim (p) (pr:p.Prime) (le:p≤Y) : ¬(p∣coord 1 0 X i ∧ p∣coord 1 0 X j) := by
    rw [ui,vj];rintro ⟨pu,pv⟩; exact unit p pr le (common_dvd pu pv _ _ _ _)
  obtain ⟨cp,nz,free⟩ := @good_beyond_cutoff a b c d Y 1 0 0 X Pmax hx (by decide) (by decide) ha irr
    (by simpa using hP) (by simpa using hP₂) (i,j) hg avoid prim
  change (coord 1 0 X i).Coprime (coord 1 0 X j) at cp
  change form a b c d (coord 1 0 X i) (coord 1 0 X j)≠0 at nz
  change ∀p:ℕ,p.Prime → Y<p → ¬p^2∣(form a b c d (coord 1 0 X i) (coord 1 0 X j)).natAbs at free
  rw [ui,vj] at cp nz free
  refine ⟨z.1,z.2,hu,hv,cp,nz,Nat.squarefree_iff_prime_squarefree.mpr ?_,unit⟩
  intro p pr dv
  rw [←pow_two] at dv
  by_cases l:p≤Y
  · exact unit p pr l (Int.natCast_dvd.mpr ((dvd_pow_self p (by decide : 2≠0)).trans dv))
  · exact free p pr (by omega) dv

#print axioms extract_pair
end ThreeCubesResearch.SquarefreeBonferroni
