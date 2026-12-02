import CubicHarmonicRootLabels
import CubicHarmonicRoughAnchor
import CubicHarmonicRoughDeletion

/-! Every squarefree primitive survivor hits the prescribed set of obstructing
primes, and a distinct anchor factor bounds its obstructing prime strictly
below t^13001. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicObstructionCover
open Finset PrimeDenominatorForms SquarefreeCubicSlopeExceptional SquarefreeCubicSlopeLattices
  CubicHarmonicRoughRows CubicHarmonicRootLabels CubicHarmonicRoughAnchor
  CubicHarmonicRoughDeletion SquarefreeCubicParameters SquarefreeBonferroni HBMTranslatedShortLines
open scoped Classical

def Blocking (E : ℕ→Prop) (a b c d : ℤ) (K : ℕ) : Prop :=
  ∀ z : ℕ×ℕ, z.1.Coprime z.2 → val a b c d z≠0 → Squarefree (val a b c d z).natAbs →
    Rough a b c d K z → ∃p : ℕ, p.Prime ∧ E p ∧ (p:ℤ)∣val a b c d z

def charged (E : ℕ→Prop) (t Y : ℕ) :=
  (Nat.primesBelow (t^13001)).filter fun p => Y<p ∧ E p

theorem mem_charged {E : ℕ→Prop} {t Y p : ℕ} : p∈charged E t Y ↔ p.Prime ∧ Y<p ∧ p<t^13001 ∧ E p := by
  simp [charged,Nat.mem_primesBelow,and_assoc,and_comm,and_left_comm]

theorem cap_prime {a b c d : ℤ} {t u v p q : ℕ}
    (two : 2≤t) (coef : 8*coeffSize a b c d≤t) (uHi : u≤2*t^7000) (vHi : v≤2*t^7000)
    (nz : form a b c d u v≠0) (pp : p.Prime) (qp : q.Prime)
    (pd : (p:ℤ)∣form a b c d u v) (qd : (q:ℤ)∣form a b c d u v)
    (low : t^8000<q) (high : q≤t^9000) : p<t^13001 := by
  have tp : 0<t := by omega
  by_cases eq : p=q
  · exact eq ▸ high.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide))
  have dv := ((Nat.coprime_primes pp qp).mpr eq).mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp pd) (Int.natCast_dvd.mp qd)
  have lim := (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv).trans
    ((value_natAbs_le a b c d uHi vHi).trans (height tp coef))
  by_contra! contra
  have g : t^21001<p*q := by
    rw [show t^21001=t^13001*t^8000 by rw [←pow_add]]
    exact Nat.mul_lt_mul_of_le_of_lt contra low (by first | exact pp.pos | exact pow_pos tp _)
  omega

/-- Only rough values in a fixed polynomial height range enter the density argument. -/
def RestrictedBlocking (E : ℕ→Prop) (a b c d : ℤ) (K : ℕ) : Prop :=
  ∀ (Y : ℕ) (z : ℕ×ℕ), K≤Y → 0<Y → (val a b c d z).natAbs<Y^24002 →
    z.1.Coprime z.2 → val a b c d z≠0 → Squarefree (val a b c d z).natAbs →
    Rough a b c d Y z → ∃p : ℕ,p.Prime ∧ E p ∧ (p:ℤ)∣val a b c d z

theorem restrict {E : ℕ→Prop} {a b c d : ℤ} {K : ℕ} (h : Blocking E a b c d K) :
    RestrictedBlocking E a b c d K := by
  intro Y z kY _ _ cp nz sq rough
  exact h z cp nz sq (fun l hl => rough l ((mem_pool ..).mpr ⟨((mem_pool ..).mp hl).1,((mem_pool ..).mp hl).2.trans kY⟩))

theorem cover_restricted {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (E : ℕ→Prop) {K t Y : ℕ} (hits : RestrictedBlocking E a b c d K)
    (two : 2≤t) (coef : 8*coeffSize a b c d≤t) (cut : K≤Y) (yp : 0<Y) (raw : t^21001<Y^24002)
    (leading : ∀p∈charged E t Y,(a:ZMod p)≠0) :
    points a b c d t Y⊆removed a b c d (t^7000) Y (t^11000) ∪
      (lines a b c d (charged E t Y)).biUnion (fun i =>
        (row a b c d (t^7000) Y (i.2:ZMod i.1)).filter (fun z => z.1.Coprime z.2)) := by
  let X := t^7000
  let M := t^11000
  have tp : 0<t := by omega
  have W : 2*X≤M := by
    calc _≤t^4000*X := Nat.mul_le_mul_right _ (two.trans (Nat.le_self_pow (by decide) t))
         _=M := (pow_add ..).symm
  have sz : coeffSize a b c d*(2*X)^3≤M^2 := by
    exact (height tp coef).trans (by dsimp only [M];rw [←pow_mul];exact Nat.pow_le_pow_right tp (by decide))
  intro z hz
  obtain ⟨q,hq,hrow⟩ := mem_biUnion.mp hz
  obtain ⟨box,rough,qd⟩ := mem_filter.mp hrow
  by_cases gone : z∈removed a b c d X Y M
  · exact mem_union_left _ gone
  obtain ⟨cop,nz,sq⟩ := clean ha irr (pow_pos tp 7000) W sz box rough gone
  have cheap : (val a b c d z).natAbs<Y^24002 :=
    (value_natAbs_le a b c d (mem_Ico.mp (mem_product.mp box).1).2.le
      (mem_Ico.mp (mem_product.mp box).2).2.le).trans_lt ((height tp coef).trans_lt raw)
  obtain ⟨p,pp,ex,pd⟩ := hits Y z cut yp cheap cop nz sq rough
  have gt : Y<p := by
    by_contra! le
    exact rough p ((mem_pool ..).mpr ⟨pp,le⟩) pd
  have up : p<t^13001 := by
    obtain ⟨qp,_,lq,hi⟩ := primes_spec.mp hq
    exact cap_prime two coef (mem_Ico.mp (mem_product.mp box).1).2.le
      (mem_Ico.mp (mem_product.mp box).2).2.le nz pp qp pd qd lq hi
  have bel := (mem_charged (E:=E)).mpr ⟨pp,gt,up,ex⟩
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨r,hr,eq⟩ := of_factor (leading p bel) cop pd
  exact mem_union_right _ (mem_biUnion.mpr ⟨(p,r),mem_lines.mpr ⟨bel,hr⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨box,rough,eq⟩,cop⟩⟩)

#print axioms cover_restricted
end ThreeCubesResearch.CubicHarmonicObstructionCover
