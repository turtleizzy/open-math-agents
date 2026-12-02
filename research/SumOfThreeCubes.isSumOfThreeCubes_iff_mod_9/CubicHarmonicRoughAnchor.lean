import CubicHarmonicRoughRows

/-! A fixed positive fraction of the local-model mass times the reciprocal
anchor-prime mass survives the roughness sieve. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicRoughAnchor
open Finset PrimeDenominatorForms SquarefreeCubicSlopeLattices SquarefreeBonferroni
  CubicHarmonicRoughRows HBMTranslatedShortLines DegreeOnePrimeEuler SquarefreeCubicParameters
open scoped Classical

def P (a b c d : ℤ) (t : ℕ) := CubicHarmonicAnchor.primes a b c d (t^1000)
def points (a b c d : ℤ) (t Y : ℕ) :=
  (P a b c d t).biUnion (roughHits a b c d (t^7000) Y)

theorem primes_spec {a b c d : ℤ} {t p : ℕ} : p∈P a b c d t ↔
    p.Prime ∧ HasRoot a b c d p ∧ t^8000<p ∧ p≤t^9000 := by
  rw [P,CubicHarmonicAnchor.mem_primes,←pow_mul,←pow_mul]

theorem mass_identity (a b c d : ℤ) (t : ℕ) :
    (∑p∈P a b c d t,(1:ℝ)/p)=rootSum a b c d (t^9000)-rootSum a b c d (t^8000) := by
  rw [P,CubicHarmonicAnchor.prime_mass,←pow_mul,←pow_mul]

theorem height {a b c d : ℤ} {t : ℕ} (_tp : 0<t) (coef : 8*coeffSize a b c d≤t) :
    coeffSize a b c d*(2*t^7000)^3≤ t^21001 := by
  calc _=(8*coeffSize a b c d)*(t^7000)^3 := by ring
       _≤t*(t^7000)^3 := Nat.mul_le_mul_right _ coef
       _=t^21001 := by rw [show 21001=7000*3+1 by decide,pow_succ t (7000*3),pow_mul];ring

theorem count {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {t Y : ℕ} (two : 2≤t) (coef : 8*coeffSize a b c d≤t) (cut : Y≤t^8000) (A : ℝ)
    (each : ∀ p : ℕ, p.Prime → Y<p → ∀r : ZMod p,
      (∀s:ZMod p,∃z:ℤ×ℤ,residue r z=s ∧ |z.1|≤(t^6600:ℕ) ∧ |z.2|≤(t^6600:ℕ)) →
      A/40≤(p:ℝ)*(row a b c d (t^7000) Y r).card) :
      A*(rootSum a b c d (t^9000)-rootSum a b c d (t^8000))≤80*(points a b c d t Y).card := by
  let X := t^7000
  let G := points a b c d t Y
  let B := P a b c d t
  let dv (p : ℕ) (z : ℕ×ℕ) := (p:ℤ)∣val a b c d z
  have tp : 0<t := by omega
  have xp : 0<X := pow_pos tp _
  have height' : coeffSize a b c d*(2*(1*X))^3≤((t^1000)^8)^3 := by
    rw [one_mul,←pow_mul,←pow_mul]
    exact (height tp coef).trans (Nat.pow_le_pow_right tp (by decide))
  have anchor (p : ℕ) (hp : p∈B) : A*((1:ℝ)/p)≤40*(roughHits a b c d X Y p).card := by
    obtain ⟨pp,hr,lo,hi⟩ := primes_spec.mp hp
    let : Fact p.Prime := ⟨pp⟩
    have lim : a.natAbs<p := by
      apply lt_of_le_of_lt _ lo
      have C : a.natAbs≤8*coeffSize a b c d := by dsimp [coeffSize];omega
      exact (C.trans coef).trans (Nat.le_self_pow (by decide) t)
    have lead : (a:ZMod p)≠0 := fun eqn => (not_le.mpr lim)
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp eqn)))
    obtain ⟨r,h⟩ := hr.resolve_left lead
    have low := each p pp (cut.trans_lt lo) r (anchor_cover ha irr tp coef hi r h)
    have sub : (row a b c d X Y r).card≤(roughHits a b c d X Y p).card := card_le_card (row_sub X Y r h)
    have hr : (row a b c d X Y r).card*(p:ℝ)≤(roughHits a b c d X Y p).card*p := by gcongr
    rw [mul_one_div]
    apply (div_le_iff₀ (by exact_mod_cast pp.pos : 0<(p:ℝ))).mpr
    linarith only [low,hr]
  have inG (z : ℕ×ℕ) (hz : z∈G) : z∈SquarefreeCubicSpacing.box X ∧ Rough a b c d Y z := by
    obtain ⟨p,_,mem⟩ := mem_biUnion.mp hz
    exact ⟨(mem_filter.mp mem).1,(mem_filter.mp mem).2.1⟩
  have identify (p) (hp : p∈B) : roughHits a b c d X Y p=G.filter (dv p) := by
    ext z; constructor
    · intro h; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,h⟩,(mem_filter.mp h).2.2⟩
    · intro h; obtain ⟨hg,hv⟩ := mem_filter.mp h
      obtain ⟨h,rough⟩ := inG z hg
      exact mem_filter.mpr ⟨h,rough,hv⟩
  have multi (z : ℕ×ℕ) (hz : z∈G) : (B.filter (fun p => dv p z)).card ≤ 2 := by
    obtain ⟨⟨l₁,h₁⟩,⟨l₂,h₂⟩⟩ := (show (X≤z.1 ∧ z.1<2*X) ∧ (X≤z.2 ∧ z.2<2*X) by
      simpa [SquarefreeCubicSpacing.box] using (inG z hz).1)
    let w := (z.1-X,z.2-X)
    have mem : w∈SquarefreeCubicGrid.grid X := by simp [w,SquarefreeCubicGrid.grid];omega
    have vv : CubicHarmonicAnchor.val a b c d 1 0 0 X w=val a b c d z := by
      simp [CubicHarmonicAnchor.val,SquarefreeCubicGrid.coord,w,CubicHarmonicRoughRows.val,l₁,l₂]
    have old := CubicHarmonicAnchor.bounded_anchors ha irr (by decide : 0<1) (by decide : 0<1) xp height' w mem
    have ff : B.filter (fun p => dv p z)=(CubicHarmonicAnchor.primes a b c d (t^1000)).filter (fun p : ℕ => (p:ℤ)∣CubicHarmonicAnchor.val a b c d 1 0 0 X w) := by
      ext p; simp only [B,P,mem_filter,dv,vv]
    rw [ff]; exact old
  have counts : (∑p∈B,(roughHits a b c d X Y p).card)≤2*G.card := by
    calc _=∑p∈B,(G.filter (dv p)).card := sum_congr rfl (fun p hp => congrArg card (identify p hp))
         _=∑z∈G,(B.filter fun p => dv p z).card := by simp only [card_eq_sum_ones,sum_filter];rw [sum_comm]
         _≤∑_z∈G,2 := sum_le_sum multi
         _=_ := by simp [Nat.mul_comm]
  have cm : (∑p∈B,((roughHits a b c d X Y p).card:ℝ))≤2*G.card := by exact_mod_cast counts
  have raw := sum_le_sum anchor
  rw [←mul_sum,←mul_sum] at raw
  rw [←mass_identity]
  linarith only [raw,cm]

#print axioms count
end ThreeCubesResearch.CubicHarmonicRoughAnchor
