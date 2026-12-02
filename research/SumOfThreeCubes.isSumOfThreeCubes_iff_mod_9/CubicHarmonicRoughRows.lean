import CubicHarmonicCalibration
import CubicHarmonicAnchor
import HBMTranslatedShortLines

/-! Natural primitive-box parameters and translated root counts use exactly
the same roughness predicate. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicRoughRows
open Finset PrimeDenominatorForms SquarefreeCubicSlopeLattices SquarefreeCubicDensities
  CubicHarmonicLatticeSieve CubicHarmonicLatticeWeight SquarefreeBonferroni
  HBMTranslatedShortLines
open scoped Classical

def val (a b c d : ℤ) (z : ℕ×ℕ) := form a b c d z.1 z.2

def Rough (a b c d : ℤ) (Y : ℕ) (z : ℕ×ℕ) := ∀l∈pool Y,¬(l:ℤ)∣val a b c d z

def row (a b c d : ℤ) (X Y : ℕ) {p : ℕ} (r : ZMod p) :=
  (SquarefreeCubicSpacing.box X).filter (fun z => Rough a b c d Y z ∧
    (z.1:ZMod p)=r*z.2)

def roughHits (a b c d : ℤ) (X Y p : ℕ) :=
  (SquarefreeCubicSpacing.box X).filter (fun z => Rough a b c d Y z ∧ (p:ℤ)∣val a b c d z)

def castPair : (ℕ×ℕ) ↪ (ℤ×ℤ) := ⟨fun z => (z.1,z.2), by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext (Int.ofNat_inj.mp h₁) (Int.ofNat_inj.mp h₂)⟩

theorem row_card (a b c d : ℤ) (X Y : ℕ) {p : ℕ} (r : ZMod p) :
    (row a b c d X Y r).card=(sift a b c d (fiber r 0 X X X) (pool Y)).card := by
  have cast_hit (z : ℕ×ℕ) (l : ℕ) : hit a b c d (castPair z) l=false ↔ ¬(l:ℤ)∣val a b c d z := by
    change decide ((l:ℤ)∣val a b c d z)=false ↔ _
    simp
  have map : (row a b c d X Y r).map castPair=sift a b c d (fiber r 0 X X X) (pool Y) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨u,v⟩,ha,rfl⟩ := mem_map.mp hz
      obtain ⟨box,rough,eqn⟩ := mem_filter.mp ha
      obtain ⟨⟨ul,uh⟩,⟨vl,vh⟩⟩ := (show (X≤u ∧ u<2*X) ∧ (X≤v ∧ v<2*X) by simpa [SquarefreeCubicSpacing.box] using box)
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨?_,?_⟩,fun l hl => (cast_hit (u,v) l).mpr (rough l hl)⟩
      · change (((u:ℤ),(v:ℤ)) : ℤ×ℤ)∈grid X X X
        simp only [grid,mem_product,mem_Ico]
        omega
      · change ((u:ℤ):ZMod p)-r*((v:ℤ):ZMod p)=0
        simpa [sub_eq_zero] using eqn
    · intro hz
      obtain ⟨fg,hrough⟩ := mem_filter.mp hz
      obtain ⟨gridz,eqn⟩ := mem_filter.mp fg
      rcases z with ⟨u,v⟩
      obtain ⟨⟨ul,uh⟩,⟨vl,vh⟩⟩ := (show ((X:ℤ)≤u ∧ u<X+X) ∧ ((X:ℤ)≤v ∧ v<X+X) by simpa [grid] using gridz)
      have u0 : 0≤u := by omega
      have v0 : 0≤v := by omega
      have zcast : castPair (u.toNat,v.toNat)=(u,v) := Prod.ext (Int.toNat_of_nonneg u0) (Int.toNat_of_nonneg v0)
      apply mem_map.mpr
      refine ⟨(u.toNat,v.toNat),mem_filter.mpr ⟨?_,?_,?_⟩,zcast⟩
      · simp only [SquarefreeCubicSpacing.box,mem_product,mem_Ico];omega
      · intro l hl
        apply (cast_hit _ l).mp
        rw [zcast]
        exact hrough l hl
      · change (u.toNat:ZMod p)=r*v.toNat
        rw [←Int.cast_natCast (R:=ZMod p) u.toNat,←Int.cast_natCast (R:=ZMod p) v.toNat,
          Int.toNat_of_nonneg u0,Int.toNat_of_nonneg v0]
        exact sub_eq_zero.mp eqn
  rw [←map,card_map]

theorem row_sub {a b c d : ℤ} (X Y : ℕ) {p : ℕ} (r : ZMod p)
    (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0) :
    row a b c d X Y r⊆roughHits a b c d X Y p := by
  intro z hz
  obtain ⟨box,rough,eqn⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨box,rough,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simp only [val,form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,eqn]
  linear_combination (z.2:ZMod p)^3*root

theorem anchor_cover {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {t p : ℕ} [Fact p.Prime] (tp : 0<t) (coef : 8*coeffSize a b c d≤t) (max : p≤t^9000)
    (r : ZMod p) (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0) :
    ∀s:ZMod p, ∃z : ℤ×ℤ, residue r z=s ∧ |z.1|≤(t^6600:ℕ) ∧ |z.2|≤(t^6600:ℕ) := by
  obtain ⟨R,bound,cover⟩ := bounded_reps ha irr r root
  have rle : R≤t^6600 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    calc _≤8*coeffSize a b c d*p^2 := bound
         _≤t*(t^9000)^2 := Nat.mul_le_mul coef (Nat.pow_le_pow_left max 2)
         _=t^18001 := by rw [show 18001=9000*2+1 by decide,pow_succ t (9000*2),pow_mul];ring
         _≤(t^6600)^3 := by rw [←pow_mul];exact Nat.pow_le_pow_right tp (by decide)
  intro s
  obtain ⟨z,h,h₁,h₂⟩ := cover s
  have ir : (R:ℤ)≤(t^6600:ℕ) := by exact_mod_cast rle
  exact ⟨z,h,h₁.trans ir,h₂.trans ir⟩

#print axioms row_card
#print axioms anchor_cover
end ThreeCubesResearch.CubicHarmonicRoughRows
