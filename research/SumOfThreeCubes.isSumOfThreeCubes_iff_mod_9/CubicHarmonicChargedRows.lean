import CubicHarmonicRootLabels
import CubicHarmonicRoughAnchor
import CubicHarmonicRoughDeletion

/-! Aggregate cost of all rough primitive rows for an arbitrary finite prime
set: the normal slopes cost at most 63 times their reciprocal mass and the
exceptional slopes contribute a power-saving error independent of that set. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicChargedRows
open Finset PrimeDenominatorForms SquarefreeCubicSlopeExceptional SquarefreeCubicSlopeLattices
  CubicHarmonicRoughRows CubicHarmonicRootLabels CubicHarmonicBadLines HBMTranslatedShortLines
open scoped Classical

def primRow (a b c d : ℤ) (X Y : ℕ) (i : ℕ×ℕ) :=
  (row a b c d X Y (i.2:ZMod i.1)).filter fun z => z.1.Coprime z.2

theorem total {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {t Y : ℕ} (two : 2≤t) (coef : coeffSize a b c d≤t) (S : Finset ℕ)
    (pr : ∀p∈S,p.Prime) (lead : ∀p∈S,(a:ZMod p)≠0)
    (min : ∀p∈S,Y<p) (max : ∀p∈S,p<t^13001) {A : ℝ} (A0 : 0≤A)
    (each : ∀ p : ℕ, p.Prime → Y<p → ∀r : ZMod p,
      (∀s:ZMod p,∃z:ℤ×ℤ,residue r z=s ∧ |z.1|≤(t^6600:ℕ) ∧ |z.2|≤(t^6600:ℕ)) →
      (p:ℝ)*(row a b c d (t^7000) Y r).card≤21*A) :
    let U := (lines a b c d S).biUnion (primRow a b c d (t^7000) Y)
    (U.card:ℝ)≤63*A*(∑p∈S,(1:ℝ)/p)+(13001*81:ℝ)*(t^7000:ℕ)^2/(t:ℝ)^2 := by
  let L := lines a b c d S
  let X := t^7000
  let R := t^6600
  let B := badLines L R
  let f := primRow a b c d X Y
  have root (i) (hi:i∈L) : RootLine a b c d i := by
    obtain ⟨bel,hl⟩ := mem_lines.mp hi
    exact spec (pr _ bel) hl
  have price (i : ℕ×ℕ) (hi : i∈L) : ((f i).card:ℝ) ≤
      21*A*((1:ℝ)/i.1) + (if i∈B then (population X i:ℝ) else 0) := by
    obtain ⟨bel,_⟩ := mem_lines.mp hi
    have hp : 0<(i.1:ℝ) := by exact_mod_cast (pr _ bel).pos
    by_cases h : i∈B
    · rw [if_pos h]
      have sub : (f i).card≤population X i := by
        apply card_le_card
        intro z hz
        obtain ⟨rowz,cp⟩ := mem_filter.mp hz
        obtain ⟨box,_,eqn⟩ := mem_filter.mp rowz
        exact mem_filter.mpr ⟨box,cp,eqn⟩
      exact (show ((f i).card:ℝ)≤population X i by exact_mod_cast sub).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [if_neg h,add_zero,mul_one_div]
      have cv : Covers i R := by
        by_contra hn
        exact h (mem_badLines.mpr ⟨hi,hn⟩)
      have e := each i.1 (pr _ bel) (min _ bel) i.2 cv
      have sub : (f i).card ≤ (row a b c d X Y (i.2:ZMod i.1)).card := card_filter_le ..
      apply (le_div_iff₀ hp).mpr
      calc _≤(row a b c d X Y (i.2:ZMod i.1)).card*(i.1:ℝ) := by gcongr
           _≤_ := by simpa only [mul_comm (i.1:ℝ)] using e
  have bad := all_bad ha irr t two coef L root (fun i hi => max i.1 (mem_lines.mp hi).1)
  have badR : (∑i∈B,(population X i:ℝ))≤(13001*81:ℝ)*(X:ℝ)^2/(t:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity : 0<(t:ℝ)^2)).mpr
    exact_mod_cast bad
  have sumB : (∑i∈L,if i∈B then (population X i:ℝ) else 0)=∑i∈B,(population X i:ℝ) := by
    rw [←sum_filter]
    congr 1; ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun hi => (mem_badLines.mp hi).1))
  have C := sum_le_sum price
  rw [sum_add_distrib,←mul_sum,sumB] at C
  have cap := sum_recip (b:=b) (c:=c) (d:=d) pr lead
  have lift : (((L.biUnion f).card):ℝ)≤∑i∈L,((f i).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=L) (t:=f))
  change (((L.biUnion f).card):ℝ)≤_
  linarith only [lift,C,badR,mul_le_mul_of_nonneg_left cap (show 0≤21*A by positivity)]

#print axioms total
end ThreeCubesResearch.CubicHarmonicChargedRows
