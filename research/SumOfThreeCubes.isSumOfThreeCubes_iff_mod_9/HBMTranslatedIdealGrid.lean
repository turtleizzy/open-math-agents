import HBMTranslatedMobiusIdeals

/-! Exact Möbius expansion for actual ideal counts on an integral box,
using the affine coordinates before and after divisibility by m. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealGrid
open scoped Classical ArithmeticFunction.Moebius
open Finset NumberField PrimeDenominatorForms HBMTranslatedNormIdeal HBMTranslatedMobiusIdeals
open HBMTranslatedCompositeIncidence HBMTranslatedScaledBox HBMTranslatedDyadic HBMTranslatedPrimitive

def point (M : ℕ) (r s : ℤ) {X Y : ℕ} (ij : Fin X × Fin Y) : ℤ×ℤ :=
  (r+(M:ℤ)*ij.1.val,s+(M:ℤ)*ij.2.val)

def grid (X Y M : ℕ) (r s : ℤ) : Finset (ℤ×ℤ) :=
  univ.image (point M r s (X:=X) (Y:=Y))

private theorem point_inj {M : ℕ} (mp : 0 < M) (r s : ℤ) {X Y : ℕ} :
    Function.Injective (point M r s (X:=X) (Y:=Y)) := by
  intro x y h
  have nz : (M:ℤ)≠0 := by exact_mod_cast mp.ne'
  apply Prod.ext <;> apply Fin.ext
  · have e := congrArg Prod.fst h
    change r+(M:ℤ)*x.1.val=r+(M:ℤ)*y.1.val at e
    exact_mod_cast mul_left_cancel₀ nz (add_left_cancel e)
  · have e := congrArg Prod.snd h
    change s+(M:ℤ)*x.2.val=s+(M:ℤ)*y.2.val at e
    exact_mod_cast mul_left_cancel₀ nz (add_left_cancel e)

def reducedPoint (X Y m M : ℕ) (r s : ℤ) (ij : Residues X m M r × Residues Y m M s) : ℤ×ℤ :=
  point M r s (ij.1.val,ij.2.val)

theorem filtered_eq (X Y m M : ℕ) (r s : ℤ) :
    (grid X Y M r s).filter (both m)=univ.image (reducedPoint X Y m M r s) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hm,dv⟩ := mem_filter.1 hw
    obtain ⟨ij,_,e⟩ := mem_image.1 hm
    subst w
    exact mem_image.2 ⟨(⟨ij.1,dv.1⟩,⟨ij.2,dv.2⟩),mem_univ _,rfl⟩
  · intro hw
    obtain ⟨ij,_,rfl⟩ := mem_image.1 hw
    exact mem_filter.2 ⟨mem_image.2 ⟨(ij.1.val,ij.2.val),mem_univ _,rfl⟩,ij.1.property,ij.2.property⟩

variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K
local notation "U" => gen a b c d

def contains (I : Ideal O) (w : ℤ×ℤ) : Prop := (a:O)*w.1+U*w.2∈I

theorem common_count {M : ℕ} (mp : 0 < M) (X Y m : ℕ) (r s : ℤ) (I : Ideal O) :
    ∑ w ∈ (grid X Y M r s).filter (both m),(if contains a b c d I w then 1 else 0)=
      HBMTranslatedMobiusIdeals.count a b c d I X Y m M r s := by
  rw [filtered_eq,sum_image]
  · rfl
  · intro i _ j _ eq
    have pair := point_inj mp r s eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst pair)) (Subtype.ext (congrArg Prod.snd pair))

def primitiveCount (I : Ideal O) (X Y M : ℕ) (r s : ℤ) : ℕ :=
  ∑ w ∈ (grid X Y M r s).filter (fun w => w.1.natAbs.Coprime w.2.natAbs),
    if contains a b c d I w then 1 else 0

theorem expansion {M B : ℕ} (mp : 0 < M) (X Y : ℕ) (r s : ℤ) (I : Ideal O)
    (bounded : grid X Y M r s ⊆ axis B ×ˢ axis B) :
    (primitiveCount a b c d I X Y M r s:ℤ)=
      ∑ m ∈ Icc 1 B, μ m*(HBMTranslatedMobiusIdeals.count a b c d I X Y m M r s:ℤ) := by
  let G := grid X Y M r s
  let weight (w : ℤ×ℤ) : ℤ := if contains a b c d I w then 1 else 0
  have bound (w : ℤ×ℤ) (hw : w∈G) := (axis_iff _).1 (mem_product.1 (bounded hw)).2
  have exactM := primitive_sum G B (fun w hw => ⟨Int.natAbs_pos.2 (bound w hw).1,(bound w hw).2⟩) weight
  have lift (s : Finset (ℤ×ℤ)) : (↑(∑ w ∈ s,if contains a b c d I w then (1:ℕ) else 0):ℤ)=
      ∑ w ∈ s,weight w := by simp [weight]
  rw [primitiveCount,lift,exactM]
  apply sum_congr rfl
  intro m _
  rw [←common_count a b c d mp X Y m r s I,lift]

theorem abs_nonunit_count {X Y m M : ℕ} (r s : ℤ) (I : Ideal O) (non : ¬IsUnit (M:ZMod m))
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j)) :
    HBMTranslatedMobiusIdeals.count a b c d I X Y m M r s=0 := by
  apply sum_eq_zero
  intro ij _
  exact (non (compatible fixed ij.1.property ij.2.property)).elim

#print axioms common_count
#print axioms expansion
#print axioms abs_nonunit_count
end ThreeCubesResearch.HBMTranslatedIdealGrid
