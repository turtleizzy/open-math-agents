import CubicHarmonicWindowBudget
import CubicHarmonicObstructionCover
import CubicHarmonicIntervalOverlap

/-! Every set of primes that hits all sufficiently rough primitive,
squarefree values of an irreducible binary cubic has positive lower harmonic
density. The result holds even after fixing the leading and trailing
coefficients and the finite roughness threshold. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicBlockingDensity
open Finset Filter PrimeDenominatorForms SquarefreeCubicSlopeExceptional SquarefreeCubicSlopeLattices
  CubicHarmonicRoughRows CubicHarmonicRootLabels CubicHarmonicRoughAnchor CubicHarmonicRoughDeletion
  CubicHarmonicObstructionCover SquarefreeCubicDensities CubicHarmonicLatticeSieve
  DegreeOnePrimeEuler SquarefreeBonferroni SquarefreeMertensBlocks HBMTranslatedShortLines
open scoped Classical Topology

theorem restricted_windows (mertens : MertensInput) (a b c d : ℤ) (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (E : ℕ→Prop) (K : ℕ) (hit : RestrictedBlocking E a b c d K)
    (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ t : ℕ in atTop,rootSum a b c d (t^9000)-rootSum a b c d (t^8000)≤5040*exceptionalWindow E t+ε := by
  obtain ⟨T,base⟩ := CubicHarmonicCalibration.scale mertens a b c d hc
  obtain ⟨J,classes⟩ := beyond_slopes a b c d ha irr
  obtain ⟨e,elim⟩ := exists_nat_gt (88000000/ε)
  let C := coeffSize a b c d
  let L := max (max K J) (max a.natAbs e)
  filter_upwards [eventually_ge_atTop (max (max T (8*C)) (L^8))] with t ht
  have Tt : T≤t := ((le_max_left ..).trans (le_max_left ..)).trans ht
  have C8 : 8*C≤t := ((le_max_right ..).trans (le_max_left ..)).trans ht
  have Lt : L^8≤t := (le_max_right ..).trans ht
  obtain ⟨Z,z2,zt,far,main,each⟩ := base t Tt
  let X := t^7000
  let Y := Z^7
  let V := ∏l∈pool Y,(1-density a b c d l)
  let A := (X:ℝ)^2*V
  let S := charged E t Y
  let W := ∑p∈S,(1:ℝ)/p
  let G := points a b c d t Y
  let D := removed a b c d X Y (t^11000)
  let U := (lines a b c d S).biUnion (CubicHarmonicChargedRows.primRow a b c d X Y)
  have zp : 0<Z := by omega
  have tp : 0<t := by omega
  have two : 2≤t := z2.trans zt
  have lz : L≤Z := by
    by_contra! lt
    exact (not_lt.mpr Lt) (far.trans_le (Nat.pow_le_pow_left lt.le _))
  have zY : Z≤Y := Nat.le_self_pow (by decide) Z
  have kY : K≤Y := (((le_max_left ..).trans (le_max_left ..)).trans lz).trans zY
  have jY : J≤Y := (((le_max_right ..).trans (le_max_left ..)).trans lz).trans zY
  have aY : a.natAbs≤Y := (((le_max_left ..).trans (le_max_right ..)).trans lz).trans zY
  have eZ : e≤Z := ((le_max_right ..).trans (le_max_right ..)).trans lz
  have err : 88000000≤ε*(Z:ℝ) := by
    have e' := (div_lt_iff₀ εp).mp elim
    linarith only [e',mul_le_mul_of_nonneg_left (show (e:ℝ)≤Z by exact_mod_cast eZ) εp.le]
  have cut : Y≤t^8000 := (Nat.pow_le_pow_left zt 7).trans (Nat.pow_le_pow_right tp (by decide))
  have order (p : ℕ) (hp : p∈S) := mem_charged.mp hp
  have lead (p : ℕ) (hp : p∈S) : (a:ZMod p)≠0 := fun e => (not_le.mpr (aY.trans_lt (order _ hp).2.1))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)))
  have rowest (p : ℕ) (hp : p.Prime) (lt : Y<p) (r : ZMod p)
      (rad : ∀s:ZMod p,∃z:ℤ×ℤ,residue r z=s ∧ |z.1|≤(t^6600:ℕ) ∧ |z.2|≤(t^6600:ℕ)) :
      A/40≤(p:ℝ)*(row a b c d X Y r).card ∧ (p:ℝ)*(row a b c d X Y r).card≤21*A := by
    rw [row_card]
    exact each p hp lt r 0 rad X X
  have low := count ha irr two C8 cut A (fun p hp gt r cv => (rowest p hp gt r cv).1)
  have A0 : 0≤A := by
    have v0 : 0<V := pos_of_mul_pos_right (by linarith only [main] : 0<(Z:ℝ)*V) (Nat.cast_nonneg Z)
    dsimp only [A];positivity
  have norm := CubicHarmonicChargedRows.total ha irr two ((by dsimp [C];omega : C≤8*C).trans C8) S
    (fun p hp => (order p hp).1) lead (fun p hp => (order p hp).2.1) (fun p hp => (order p hp).2.2.1) A0
    (fun p hp gt r cv => (rowest p hp gt r cv).2)
  have raw : t^21001<Y^24002 := by
    calc _<(Z^8)^21001 := Nat.pow_lt_pow_left far (by decide)
         _≤Y^24002 := by dsimp only [Y];rw [←pow_mul,←pow_mul];exact Nat.pow_le_pow_right zp (by decide)
  have ch := cover_restricted ha irr E hit two C8 kY (pow_pos zp 7) raw lead
  have cv : (G.card:ℝ)≤D.card+U.card := by exact_mod_cast (card_le_card ch).trans (card_union_le ..)
  have charge : (D.card:ℝ)≤((3*t^11000+4*(8*X^2/Y):ℕ):ℝ) := by
    exact_mod_cast (cost (pow_pos tp 7000) (pow_pos zp 7) (fun p hp lim => classes p hp (jY.trans_lt lim))
      (M:=t^11000))
  have good := CubicHarmonicWindowBudget.absorb z2 zt err main low cv charge norm
  have mass : W≤exceptionalWindow E t := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨pp,lo,up,he⟩ := order p hp
    have high : t<p^8 := far.trans_le (Nat.pow_le_pow_left (zY.trans lo.le) 8)
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,pp⟩,high,he⟩
  linarith only [good,mass]

theorem windows (mertens : MertensInput) (a b c d : ℤ) (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (E : ℕ→Prop) (K : ℕ) (hit : Blocking E a b c d K) :
    ∀ ε : ℝ,0<ε → ∀ᶠ t : ℕ in atTop,rootSum a b c d (t^9000)-rootSum a b c d (t^8000)≤5040*exceptionalWindow E t+ε :=
  restricted_windows mertens a b c d ha hc irr E K (restrict hit)

theorem restricted_density (mertens : MertensInput) (a b c d : ℤ) (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (E : ℕ→Prop) (K : ℕ) (hit : RestrictedBlocking E a b c d K) :
    ∃c₀:ℝ,0<c₀ ∧ ∀ᶠ X : ℕ in atTop,c₀*Real.log (Real.log X)≤exceptionalMass E X :=
  lower_density_of_windows a b c d irr E (restricted_windows mertens a b c d ha hc irr E K hit)

theorem density (mertens : MertensInput) (a b c d : ℤ) (ha : a≠0) (hc : IsCoprime a d)
    (irr : Irreducible (polynomial a b c d)) (E : ℕ→Prop) (K : ℕ) (hit : Blocking E a b c d K) :
    ∃c₀:ℝ,0<c₀ ∧ ∀ᶠ X : ℕ in atTop,c₀*Real.log (Real.log X)≤exceptionalMass E X :=
  lower_density_of_windows a b c d irr E (windows mertens a b c d ha hc irr E K hit)

#print axioms windows
#print axioms density
end ThreeCubesResearch.CubicHarmonicBlockingDensity
