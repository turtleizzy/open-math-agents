import HBMTranslatedMobiusBox
import HBMTranslatedLargeDivisor

/-! The small-common-divisor discrepancy on the actual translated ideal
lattice. The normalization of the excluded common primes is also exact. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedMobiusIdeals
open scoped Classical
open Finset NumberField PrimeDenominatorForms HBMTranslatedIdealLines HBMTranslatedNormIdeal
open HBMTranslatedRegularIdeals HBMTranslatedMobiusBox HBMTranslatedScaledBox
open HBMTranslatedCompositeIncidence HBMTranslatedSmallDivisor

/-- Under the fixed-divisor hypothesis, no positive integer sharing a prime
with M can divide both coordinates of even one translated input. -/
theorem compatible {a b c d r s : ℤ} {M m : ℕ}
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j))
    {i j : ℤ} (dx : (m:ℤ)∣r+M*i) (dy : (m:ℤ)∣s+M*j) : IsUnit (M:ZMod m) := by
  rw [ZMod.isUnit_iff_coprime]
  by_contra bad
  obtain ⟨p,pp,pM,pm⟩ := Nat.Prime.not_coprime_iff_dvd.1 bad
  obtain ⟨i',j',nd⟩ := fixed p pp
  have P : (p:ℤ)∣(M:ℤ) := by exact_mod_cast pM
  have S : (p:ℤ)∣(m:ℤ) := by exact_mod_cast pm
  have pr := (dvd_add_left (dvd_mul_of_dvd_left P i)).1 (S.trans dx)
  have ps := (dvd_add_left (dvd_mul_of_dvd_left P j)).1 (S.trans dy)
  have px := dvd_add pr (dvd_mul_of_dvd_left P i')
  have py := dvd_add ps (dvd_mul_of_dvd_left P j')
  apply nd
  obtain ⟨x,hx⟩ := px
  obtain ⟨y,hy⟩ := py
  rw [hx,hy]
  use (p:ℤ)^2*form a b c d x y
  unfold form
  ring

variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K
local notation "U" => gen a b c d

def count (I : Ideal O) (X Y m M : ℕ) (r s : ℤ) : ℕ :=
  ∑ ij : Residues X m M r × Residues Y m M s,
    if (a:O)*((r+(M:ℤ)*ij.1.val.val:ℤ):O)+U*((s+(M:ℤ)*ij.2.val.val:ℤ):O)∈I then 1 else 0

def tag {I : Ideal O} {M Q : ℕ} (reg : Regular a b c d I M Q) : ℕ×ℕ :=
  (I.absNorm,(slope a b c d I rfl reg.squarefree reg.leading).val)

theorem tag_injective {I J : Ideal O} {M Q : ℕ} (left : Regular a b c d I M Q)
    (right : Regular a b c d J M Q) (eq : tag a b c d left=tag a b c d right) : I=J := by
  have e : I.absNorm=J.absNorm := congrArg Prod.fst eq
  apply slope_injective a b c d rfl e.symm left.squarefree left.leading left.conductor
  let : NeZero I.absNorm := ⟨left.squarefree.ne_zero⟩
  apply ZMod.val_injective
  have move {q : ℕ} (same : J.absNorm=q) (sq : Squarefree q) (ha : IsUnit (a:ZMod q)) :
      (slope a b c d J same sq ha).val=(slope a b c d J rfl right.squarefree right.leading).val := by
    subst q
    rfl
  rw [move e.symm]
  exact congrArg Prod.snd eq

theorem good_tag (ai : a≠0) {I : Ideal O} {M Q : ℕ} (reg : Regular a b c d I M Q) :
    Good a b c d Q (tag a b c d reg) := by
  let t := slope a b c d I rfl reg.squarefree reg.leading
  let : NeZero I.absNorm := ⟨reg.squarefree.ne_zero⟩
  refine ⟨reg.squarefree,reg.upper,t.val_lt,reg.leading,?_,?_⟩
  · change IsUnit (t.val:ZMod I.absNorm)
    rw [ZMod.natCast_zmod_val]
    exact slope_unit a b c d _ rfl _ ai reg.leading reg.trailing
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
    change ((form a b c d t.val 1:ℤ):ZMod I.absNorm)=0
    simpa only [form,one_pow,mul_one,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
      using slope_root a b c d I rfl reg.squarefree ai reg.leading

theorem count_tag {I : Ideal O} {M Q : ℕ} (reg : Regular a b c d I M Q) (X Y m : ℕ) (r s : ℤ) :
    count a b c d I X Y m M r s=commonCount X Y m M r s (tag a b c d reg) := by
  let t := slope a b c d I rfl reg.squarefree reg.leading
  let : NeZero I.absNorm := ⟨reg.squarefree.ne_zero⟩
  unfold count commonCount
  apply sum_congr rfl
  intro ij _
  apply if_congr _ rfl rfl
  rw [on_line a b c d I rfl reg.squarefree reg.leading,←ZMod.intCast_eq_intCast_iff]
  let x : ℤ := r+(M:ℤ)*ij.1.val.val
  let y : ℤ := s+(M:ℤ)*ij.2.val.val
  change (x:ZMod I.absNorm)=t*(y:ZMod I.absNorm) ↔ (x:ZMod I.absNorm)=(((t.val:ℤ)*y:ℤ):ZMod I.absNorm)
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]

/-- Summed actual regular-ideal discrepancy on the original box after
requiring m to divide both translated coordinates. -/
theorem discrepancy (ai : a≠0) (ideals : Finset (Ideal O)) {m M Q : ℕ}
    (good : ∀ I∈ideals,Regular a b c d I M Q) (mp : 0 < m) (unit : IsUnit (M:ZMod m))
    (r s : ℤ) (X Y : ℕ) :
    let A := spanLen X m (start m M r unit)
    let B := spanLen Y m (start m M s unit)
    ∑ I ∈ ideals,|(count a b c d I X Y m M r s:ℝ)-(A:ℝ)*B/(I.absNorm/(Nat.gcd I.absNorm m):ℕ)| ≤
      (m.divisors.card:ℝ)^3*(2*(Q:ℝ)*divisorMax a b c d Q*(∑ n ∈ Icc 1 Q,1/(n:ℝ))^3) := by
  let label (i : ideals) := tag a b c d (good i.val i.property)
  let lines := ideals.attach.image label
  have inj : Function.Injective label := fun _ _ eq => Subtype.ext (tag_injective a b c d _ _ eq)
  have valid : ∀ L∈lines,Good a b c d Q L := by
    intro L hl
    obtain ⟨i,_,rfl⟩ := mem_image.1 hl
    exact good_tag a b c d ai (good i.val i.property)
  have um : ∀ L∈lines,IsUnit (M:ZMod L.1) := by
    intro L hl
    obtain ⟨i,_,rfl⟩ := mem_image.1 hl
    exact (good i.val i.property).modulus
  apply le_trans _ (HBMTranslatedMobiusBox.discrepancy ai hir.out mp unit r s X Y lines valid um)
  apply le_of_eq
  rw [←sum_attach ideals]
  unfold lines
  rw [sum_image (fun _ _ _ _ eq => inj eq)]
  apply sum_congr rfl
  intro i _
  rw [count_tag a b c d (good i.val i.property)]
  rfl
#print axioms compatible
#print axioms discrepancy
end ThreeCubesResearch.HBMTranslatedMobiusIdeals
