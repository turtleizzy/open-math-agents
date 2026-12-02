import SquarefreeCubicSlopeLattices
import HBMTranslatedShortLines

/-! Controlling the slopes whose lattice does not have sufficiently small representatives. -/
namespace ThreeCubesResearch.SquarefreeCubicSlopeExceptional

open Finset PrimeDenominatorForms
open SquarefreeCubicSlopeLattices HBMTranslatedShortLines

/-- The second coordinate of a line label is the canonical integer representing its root. -/
structure RootLine (a b c d : ℤ) (i : ℕ × ℕ) : Prop where
  prime : i.1.Prime
  root_lt : i.2 < i.1
  root : (a:ZMod i.1)*(i.2:ZMod i.1)^3+(b:ZMod i.1)*(i.2:ZMod i.1)^2+
    (c:ZMod i.1)*(i.2:ZMod i.1)+d=0

/-- Every coset of the indicated slope lattice has a vector in the radius-R square. -/
def Covers (i : ℕ × ℕ) (R : ℕ) : Prop :=
  ∀ s : ZMod i.1, ∃ v : ℤ × ℤ, residue (i.2:ZMod i.1) v = s ∧
    |v.1|≤(R:ℤ) ∧ |v.2|≤(R:ℤ)

noncomputable def badLines (lines : Finset (ℕ × ℕ)) (R : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact lines.filter fun i => ¬Covers i R

theorem mem_badLines {lines : Finset (ℕ × ℕ)} {i : ℕ × ℕ} {R : ℕ} :
    i ∈ badLines lines R ↔ i ∈ lines ∧ ¬Covers i R := by classical simp [badLines]

theorem bad_witness {a b c d : ℤ} {i : ℕ × ℕ} (line : RootLine a b c d i)
    {T R : ℕ} (radius : 2*(i.1/(T+1))≤R) (bad : ¬Covers i R) :
    ∃ v : ℤ × ℤ, Witness a b c d i v ∧ height v≤T := by
  let _ : Fact i.1.Prime := ⟨line.prime⟩
  rcases short_or_cover (i.2:ZMod i.1) (K:=T+1) (by omega) with h|h
  · obtain ⟨u,v,_,ht,hs,hy⟩ := h
    exact ⟨(u,v),⟨line.prime,line.root_lt,line.root,hs,hy⟩,Nat.le_of_lt_succ ht⟩
  · apply False.elim (bad ?_)
    intro s
    obtain ⟨v,hv,hx,hy⟩ := h s
    have rz : ((2*(i.1/(T+1)):ℕ):ℤ) ≤ (R:ℤ) := by exact_mod_cast radius
    exact ⟨v,hv,hx.trans rz,hy.trans rz⟩

/-- Deterministically at most (2T+1)² bad prime-root lattices occur in a range
with p≥Q, 2⌊p/(T+1)⌋≤R, and coefficient norm times T³ below Q². -/
theorem count_bad {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (lines : Finset (ℕ × ℕ)) {Q T R : ℕ} (roots : ∀ i ∈ lines, RootLine a b c d i)
    (lower : ∀ i ∈ lines, Q ≤ i.1) (radius : ∀ i ∈ lines, 2*(i.1/(T+1))≤R)
    (size : coeffSize a b c d*T^3 < Q^2) : (badLines lines R).card≤(2*T+1)^2 := by
  classical
  let B := badLines lines R
  have sel (i : ℕ × ℕ) : ∃ v : ℤ × ℤ, (Witness a b c d i v ∧ height v≤T) ∨ i∉B := by
    by_cases hi : i∈B
    · obtain ⟨hl,hb⟩ := mem_badLines.mp hi
      obtain ⟨v,hv⟩ := bad_witness (roots i hl) (radius i hl) hb
      exact ⟨v,Or.inl hv⟩
    · exact ⟨(0,0),Or.inr hi⟩
  choose v hs using sel
  have hv (i) (hi : i∈B) := (hs i).resolve_right (not_not.mpr hi)
  have hc := count_short ha irr B v (fun i hi => (hv i hi).1)
    (fun i hi => lower i (mem_badLines.mp hi).1) size
  rw [filter_eq_self.mpr (fun i hi => (hv i hi).2)] at hc
  exact hc

/-- The reciprocal mass of the bad lines, counted with their distinct root labels. -/
theorem mass_bad {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (lines : Finset (ℕ × ℕ)) {Q T R : ℕ} (hQ : 0<Q)
    (roots : ∀ i ∈ lines, RootLine a b c d i) (lower : ∀ i ∈ lines, Q ≤ i.1)
    (radius : ∀ i ∈ lines, 2*(i.1/(T+1))≤R) (size : coeffSize a b c d*T^3 < Q^2) :
    ∑ i ∈ badLines lines R, 1/(i.1:ℚ) ≤ ((2*T+1)^2:ℕ)/(Q:ℚ) := by
  calc
    _ ≤ ∑ _i ∈ badLines lines R, 1/(Q:ℚ) := by
      apply sum_le_sum
      intro i hi
      exact one_div_le_one_div_of_le (by exact_mod_cast hQ)
        (by exact_mod_cast lower i (mem_badLines.mp hi).1)
    _ = ((badLines lines R).card:ℚ)/Q := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast count_bad ha irr lines roots lower radius size

/-- Total cost at the bad lines in a dyadic square of primitive parameters. -/
theorem primitive_bad {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    (lines : Finset (ℕ × ℕ)) {Q T R X : ℕ} (hQ : 0<Q) (hX : 0<X)
    (roots : ∀ i ∈ lines, RootLine a b c d i) (lower : ∀ i ∈ lines, Q ≤ i.1)
    (radius : ∀ i ∈ lines, 2*(i.1/(T+1))≤R) (size : coeffSize a b c d*T^3 < Q^2) :
    (∑ i ∈ badLines lines R, ((SquarefreeCubicSpacing.box X).filter fun z =>
       z.1.Coprime z.2 ∧ (z.1:ZMod i.1)=(i.2:ZMod i.1)*z.2).card)
      ≤ (2*T+1)^2*(8*X^2/Q+1) := by
  calc
    _ ≤ ∑ _i ∈ badLines lines R, (8*X^2/Q+1) := by
      apply sum_le_sum
      intro i hi
      have hl := (mem_badLines.mp hi).1
      exact (SquarefreeCubicSpacing.count_class X i.1 hX (roots i hl).prime.pos _).trans
        (Nat.add_le_add_right (Nat.div_le_div_left (lower i hl) hQ) _)
    _ = (badLines lines R).card*(8*X^2/Q+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (count_bad ha irr lines roots lower radius size)

#print axioms count_bad
#print axioms mass_bad
#print axioms primitive_bad
end ThreeCubesResearch.SquarefreeCubicSlopeExceptional
