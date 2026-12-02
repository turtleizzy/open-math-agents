import HBMTranslatedScaledBox

/-! Actual translated root-line counts in which both coordinates are
divisible by a positive Möbius divisor. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedMobiusBox
open scoped Classical
open Finset PrimeDenominatorForms HBMTranslatedRectangle HBMTranslatedWeighted
open HBMTranslatedSmallDivisor HBMTranslatedScaledBox HBMTranslatedStrippedRoots HBMTranslatedCompositeIncidence

def commonCount (X Y m M : ℕ) (r s : ℤ) (L : ℕ×ℕ) : ℕ :=
  ∑ ij : Residues X m M r × Residues Y m M s,
    if r+(M:ℤ)*ij.1.val.val ≡ (L.2:ℤ)*(s+(M:ℤ)*ij.2.val.val) [ZMOD (L.1:ℤ)] then 1 else 0

def offset (M : ℕ) (r s : ℤ) (R : ℕ×ℕ) : ZMod R.1 :=
  if h : IsUnit (M:ZMod R.1) then (↑(h.unit⁻¹):ZMod R.1)*((R.2:ZMod R.1)*s-r) else 0

private theorem affine {q M t : ℕ} (unit : IsUnit (M:ZMod q)) (r s : ℤ) (i j : ℕ) :
    r+(M:ℤ)*i ≡ (t:ℤ)*(s+(M:ℤ)*j) [ZMOD (q:ℤ)] ↔
      (i:ZMod q)-((t%q:ℕ):ZMod q)*j=offset M r s (q,t%q) := by
  rw [←ZMod.intCast_eq_intCast_iff]
  unfold offset
  simp only [dif_pos unit,ZMod.natCast_mod,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have eq : (M:ZMod q)*(↑(unit.unit⁻¹):ZMod q)=1 := by
    exact (congrArg (fun z : ZMod q => z*(↑(unit.unit⁻¹):ZMod q)) unit.unit_spec).symm.trans (by simp)
  constructor
  · intro h
    apply unit.mul_right_inj.1
    rw [←mul_assoc,eq,one_mul]
    linear_combination h
  · intro h
    have he := congrArg (fun z : ZMod q => (M:ZMod q)*z) h
    rw [←mul_assoc,eq,one_mul] at he
    linear_combination he

/-- The count with both divisibility conditions is exactly a translated root
line at the divided modulus, with the stated finite lengths on both sides. -/
theorem exact_count (X Y : ℕ) {m M : ℕ} (mp : 0 < m) (r s : ℤ) (unit : IsUnit (M:ZMod m))
    (L : ℕ×ℕ) (qp : 0<L.1) (uM : IsUnit (M:ZMod L.1)) :
    let R := reduce (common m L) L
    let A := spanLen X m (start m M r unit)
    let B := spanLen Y m (start m M s unit)
    let r' := (r+(M:ℤ)*start m M r unit)/(m:ℤ)
    let s' := (s+(M:ℤ)*start m M s unit)/(m:ℤ)
    commonCount X Y m M r s L=rectangleCount A B (R.2:ZMod R.1) (offset M r' s' R) := by
  let R := reduce (common m L) L
  let h := L.1/Nat.gcd L.1 m
  have hq : h∣L.1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have uM' : IsUnit (M:ZMod h) := by simpa using uM.map (ZMod.castHom hq (ZMod h))
  dsimp only
  unfold commonCount rectangleCount SplitPrimeFourier.pointCount
  symm
  apply Fintype.sum_equiv ((sideEquiv X mp r unit).prodCongr (sideEquiv Y mp s unit))
  intro ij
  apply if_congr _ rfl rfl
  symm
  change (r+(M:ℤ)*(sideEquiv X mp r unit ij.1).val.val ≡ (L.2:ℤ)*(s+(M:ℤ)*(sideEquiv Y mp s unit ij.2).val.val) [ZMOD (L.1:ℤ)]) ↔ _
  rw [along mp r unit,along mp s unit,strip_line qp]
  exact affine uM' _ _ _ _

/-- The small-divisor comparison now counts the original translated pairs,
with both coordinate divisibilities imposed in their original box. -/
theorem discrepancy {a b c d : ℤ} (ai : a≠0) (irr : Irreducible (polynomial a b c d))
    {Q m M : ℕ} (mp : 0 < m) (unit : IsUnit (M:ZMod m)) (r s : ℤ) (X Y : ℕ)
    (lines : Finset (ℕ×ℕ)) (valid : ∀ L∈lines,Good a b c d Q L) (um : ∀ L∈lines,IsUnit (M:ZMod L.1)) :
    let A := spanLen X m (start m M r unit)
    let B := spanLen Y m (start m M s unit)
    ∑ L ∈ lines,|(commonCount X Y m M r s L:ℝ)-(A:ℝ)*B/(L.1/(Nat.gcd L.1 m):ℕ)| ≤
      (m.divisors.card:ℝ)^3*(2*(Q:ℝ)*divisorMax a b c d Q*(∑ n ∈ Icc 1 Q,1/(n:ℝ))^3) := by
  let A := spanLen X m (start m M r unit)
  let B := spanLen Y m (start m M s unit)
  let r' := (r+(M:ℤ)*start m M r unit)/(m:ℤ)
  let s' := (s+(M:ℤ)*start m M s unit)/(m:ℤ)
  let v (_g : ℕ) (R : ℕ×ℕ) := offset M r' s' R
  apply le_trans _ (small_divisor_box ai irr mp lines valid (fun _ _ => A) (fun _ _ => B) v)
  apply le_of_eq
  apply sum_congr rfl
  intro L hl
  rw [exact_count X Y mp r s unit L (valid L hl).squarefree.ne_zero.bot_lt (um L hl)]
  rfl
#print axioms exact_count
#print axioms discrepancy
end ThreeCubesResearch.HBMTranslatedMobiusBox
