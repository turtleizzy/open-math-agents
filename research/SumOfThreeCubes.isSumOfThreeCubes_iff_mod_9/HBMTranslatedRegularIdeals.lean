import HBMTranslatedIdealLines
import HBMTranslatedWeighted

/-! Divisor-weighted discrepancy for the cubic field ideals of regular
squarefree norm, prior to imposing primitive coordinates. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedRegularIdeals
open scoped Classical
open Finset NumberField PrimeDenominatorForms HBMTranslatedIdealLines HBMTranslatedNormIdeal
open HBMTranslatedWeighted HBMTranslatedRectangle HBMTranslatedShortLines
variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "L" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 L
local notation "U" => gen a b c d

def idealCount (I : Ideal O) (M : ℕ) (r s : ℤ) (X Y : ℕ) : ℕ :=
  ∑ ij : Fin X × Fin Y,if
    (a:O)*((r+(M:ℤ)*ij.1.val:ℤ):O)+U*((s+(M:ℤ)*ij.2.val:ℤ):O)∈I then 1 else 0

private def offset (M : ℕ) (r s : ℤ) (tag : ℕ×ℕ) : ZMod tag.1 :=
  if h : IsUnit (M:ZMod tag.1) then (↑(h.unit⁻¹):ZMod tag.1)*((tag.2:ZMod tag.1)*s-r) else 0

structure Regular (I : Ideal O) (M Q : ℕ) : Prop where
  squarefree : Squarefree I.absNorm
  upper : I.absNorm≤2*Q
  leading : IsUnit (a:ZMod I.absNorm)
  trailing : IsUnit (d:ZMod I.absNorm)
  modulus : IsUnit (M:ZMod I.absNorm)
  conductor : IsUnit (RingOfIntegers.exponent U:ZMod I.absNorm)

private def label {I : Ideal O} {M Q : ℕ} (reg : Regular a b c d I M Q) : ℕ×ℕ :=
  (I.absNorm,(slope a b c d I rfl reg.squarefree reg.leading).val)

private theorem label_injective {I J : Ideal O} {M Q : ℕ}
    (left : Regular a b c d I M Q) (right : Regular a b c d J M Q)
    (eq : label a b c d left=label a b c d right) : I=J := by
  have e : I.absNorm=J.absNorm := congrArg Prod.fst eq
  apply slope_injective a b c d rfl e.symm left.squarefree left.leading left.conductor
  let : NeZero I.absNorm := ⟨left.squarefree.ne_zero⟩
  apply ZMod.val_injective
  have transport {q : ℕ} (same : J.absNorm=q) (sq : Squarefree q) (ha : IsUnit (a:ZMod q)) :
      (slope a b c d J same sq ha).val=(slope a b c d J rfl right.squarefree right.leading).val := by
    subst q
    rfl
  rw [transport e.symm]
  exact congrArg Prod.snd eq

private theorem rectangle {I : Ideal O} {M Q : ℕ} (reg : Regular a b c d I M Q)
    (r s : ℤ) (X Y : ℕ) :
    idealCount a b c d I M r s X Y=rectangleCount X Y ((label a b c d reg).2:ZMod I.absNorm)
      (offset M r s (label a b c d reg)) := by
  let t := slope a b c d I rfl reg.squarefree reg.leading
  let : NeZero I.absNorm := ⟨reg.squarefree.ne_zero⟩
  have mod_t : (((label a b c d reg).2:ℕ):ZMod I.absNorm)=t := ZMod.natCast_zmod_val _
  have minv : (M:ZMod I.absNorm)*(↑(reg.modulus.unit⁻¹):ZMod I.absNorm)=1 := by
    calc
      _ = (reg.modulus.unit:ZMod I.absNorm)*(↑(reg.modulus.unit⁻¹):ZMod I.absNorm) := by rw [reg.modulus.unit_spec]
      _ = 1 := by simp
  unfold idealCount rectangleCount SplitPrimeFourier.pointCount
  apply sum_congr rfl
  intro ij _
  apply if_congr _ rfl rfl
  rw [on_line a b c d I rfl reg.squarefree reg.leading]
  push_cast
  change ((r:ZMod I.absNorm)+M*ij.1.val)=t*((s:ZMod I.absNorm)+M*ij.2.val) ↔ _
  rw [mod_t]
  have off : offset M r s (label a b c d reg)=(↑(reg.modulus.unit⁻¹):ZMod I.absNorm)*(t*(s:ZMod I.absNorm)-(r:ZMod I.absNorm)) := by
    dsimp only [offset]
    rw [dif_pos reg.modulus,mod_t]
  rw [off]
  constructor
  · intro h
    apply reg.modulus.mul_right_inj.1
    rw [←mul_assoc,minv,one_mul]
    linear_combination h
  · intro h
    have he := congrArg (fun z : ZMod I.absNorm => (M:ZMod I.absNorm)*z) h
    rw [←mul_assoc,minv,one_mul] at he
    linear_combination he

/-- Sum of actual ideal-count discrepancies. All squarefree-norm ideals
prime to the two endpoint coefficients, modulus and conductor qualify;
any finite subfamily is allowed. -/
theorem weighted_ideal_box (ai : a≠0) (ideals : Finset (Ideal O)) (M Q : ℕ)
    (good : ∀ I ∈ ideals,Regular a b c d I M Q) (r s : ℤ) (X Y l : ℕ) {k : ℕ} (hk : 0<k) :
    let C := ((k:ℝ)^k)^(2^k:ℕ)
    (∑ I ∈ ideals,(I.absNorm.divisors.card:ℝ)^l*
      |(idealCount a b c d I M r s X Y:ℝ)-(X:ℝ)*Y/I.absNorm|)^k ≤
      (C*(2*Q))^l*(2*(Q:ℝ)*(1+Real.log Q)^3)^k*(C*(coeffSize a b c d)*(Q:ℝ)^3) := by
  let tag (i : ideals) := label a b c d (good i.1 i.2)
  let lines := ideals.attach.image tag
  have inj : Function.Injective tag := by
    intro i j eq
    exact Subtype.ext (label_injective a b c d (good i.1 i.2) (good j.1 j.2) eq)
  have valid (tag' : ℕ×ℕ) (hl : tag'∈lines) :
      0<tag'.1 ∧ tag'.1≤2*Q ∧ tag'.2<tag'.1 ∧ IsUnit (tag'.2:ZMod tag'.1) ∧
        (tag'.1:ℤ)∣form a b c d tag'.2 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.1 hl
    let reg := good i.1 i.2
    let t := slope a b c d i.1 rfl reg.squarefree reg.leading
    let : NeZero i.1.absNorm := ⟨reg.squarefree.ne_zero⟩
    refine ⟨reg.squarefree.ne_zero.bot_lt,reg.upper,t.val_lt,?_,?_⟩
    · change IsUnit (t.val:ZMod i.1.absNorm)
      rw [ZMod.natCast_zmod_val]
      exact slope_unit a b c d _ rfl _ ai reg.leading reg.trailing
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
      change ((form a b c d t.val 1:ℤ):ZMod i.1.absNorm)=0
      simpa only [form,one_pow,mul_one,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
        using slope_root a b c d i.1 rfl reg.squarefree ai reg.leading
  have bound := weighted_box_pow ai hir.out lines valid (fun _ => X) (fun _ => Y) (offset M r s) l hk
  apply le_trans _ bound
  apply le_of_eq
  congr 1
  change _=∑ x ∈ (ideals.attach.image tag),(x.1.divisors.card:ℝ)^l*errorAt x X Y (offset M r s x)
  rw [sum_image (fun _ _ _ _ h => inj h),←sum_attach ideals]
  apply sum_congr rfl
  intro i _
  simp only [errorAt,tag,label]
  rw [rectangle a b c d (good i.1 i.2)]
  rfl
#print axioms weighted_ideal_box
end ThreeCubesResearch.HBMTranslatedRegularIdeals
