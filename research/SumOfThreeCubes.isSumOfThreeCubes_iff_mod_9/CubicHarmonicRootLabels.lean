import CubicHarmonicRoughRows
import CubicHarmonicBadLines

/-! Canonical integer labels for the at most three slope classes of any
primitive value divisible by a prime away from the leading coefficient. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicRootLabels
open Finset Polynomial PrimeDenominatorForms SquarefreeCubicSlopeExceptional CubicHarmonicRoughRows
open scoped Classical

def labels (a b c d : ℤ) (p : ℕ) := (range p).filter fun r:ℕ =>
  (a:ZMod p)*(r:ZMod p)^3+b*(r:ZMod p)^2+c*(r:ZMod p)+d=0

theorem spec {a b c d : ℤ} {p : ℕ} (pp : p.Prime) {r : ℕ} (bel : r∈labels a b c d p) :
    RootLine a b c d (p,r) := ⟨pp,mem_range.mp (mem_filter.mp bel).1,(mem_filter.mp bel).2⟩

theorem card {a b c d : ℤ} {p : ℕ} [Fact p.Prime] (lead : (a:ZMod p)≠0) :
    (labels a b c d p).card≤3 := by
  let f : (ZMod p)[X] := C (a:ZMod p)*X^3+C (b:ZMod p)*X^2+C (c:ZMod p)*X+C (d:ZMod p)
  have dg : f.natDegree=3 := by dsimp [f];compute_degree!
  have nz : f≠0 := by intro z;simp [z] at dg
  apply le_trans (b:=f.roots.toFinset.card) _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq dg))
  apply card_le_card_of_injOn (fun r : ℕ => (r:ZMod p))
  · intro n hn
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by simpa [IsRoot,f] using (mem_filter.mp hn).2))
  · intro n hn m hm eqn
    have nlo := mem_range.mp (mem_filter.mp hn).1
    have mlo := mem_range.mp (mem_filter.mp hm).1
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt nlo,Nat.mod_eq_of_lt mlo] using congrArg ZMod.val eqn

theorem of_factor {a b c d : ℤ} {p : ℕ} [Fact p.Prime] (lead : (a:ZMod p)≠0)
    {u v : ℕ} (cp : u.Coprime v) (div : (p:ℤ)∣form a b c d u v) :
    ∃r∈labels a b c d p,(u:ZMod p)=(r:ZMod p)*(v:ZMod p) := by
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr div
  simp only [form,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at eq
  have vn : (v:ZMod p)≠0 := by
    intro v0
    have un : (u:ZMod p)=0 := by simpa [v0,lead] using eq
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Fact.out,(ZMod.natCast_eq_zero_iff ..).mp un,
      (ZMod.natCast_eq_zero_iff ..).mp v0⟩) cp
  let r := (u:ZMod p)/v
  have root : (a:ZMod p)*r^3+b*r^2+c*r+d=0 := by dsimp only [r];field_simp;linear_combination eq
  have ru : r*v=u := div_mul_cancel₀ _ vn
  exact ⟨r.val,mem_filter.mpr ⟨mem_range.mpr r.val_lt,by simpa using root⟩,by simpa using ru.symm⟩

def lines (a b c d : ℤ) (P : Finset ℕ) := P.biUnion (fun p => {p} ×ˢ labels a b c d p)

theorem mem_lines {a b c d : ℤ} {P : Finset ℕ} {i : ℕ×ℕ} :
    i∈lines a b c d P ↔ i.1∈P ∧ i.2∈labels a b c d i.1 := by
  simp [lines,Prod.ext_iff]

theorem sum_recip {a b c d : ℤ} {P : Finset ℕ} (pp : ∀p∈P,p.Prime)
    (lead : ∀p∈P,(a:ZMod p)≠0) :
    (∑i∈lines a b c d P,(1:ℝ)/i.1)≤3*∑p∈P,(1:ℝ)/p := by
  have sep : Set.PairwiseDisjoint (↑P) (fun p => {p} ×ˢ labels a b c d p) := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    exact ne ((mem_singleton.mp (mem_product.mp hx).1).symm.trans (mem_singleton.mp (mem_product.mp hy).1))
  rw [lines,sum_biUnion sep,mul_sum]
  apply sum_le_sum
  intro p hp
  let : Fact p.Prime := ⟨pp p hp⟩
  simp only [sum_product,sum_singleton,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card (lead p hp)) (by positivity)

#print axioms sum_recip
#print axioms of_factor
end ThreeCubesResearch.CubicHarmonicRootLabels
