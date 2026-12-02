import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-! A local density calculation and a finite counting formulation of
cube cancellation. For p congruent to 2 modulo 3, the equation for the
twisted target p³n has 2p⁶−p⁴ solutions modulo p³. Exactly p⁶ classes
have all three coordinates divisible by p. The parametrization below
uses the bijective cube map on units.

A global solution with the three coordinates divisible by p at height pB
corresponds to a solution for n at height B. The positive global excess
hypothesized in of_twist_excess remains to be proved for arbitrary locally
admissible n. These density calculations concern residues modulo p³. -/

namespace ThreeCubesResearch.PrimeTwistDensity
open Classical
open scoped BigOperators

private theorem units_cube_bijective {p : ℕ} (hp : p.Prime) (h : p%3=2) (k : ℕ) :
    Function.Bijective (fun x : (ZMod (p^(k+1)))ˣ => x^3) := by
  have h1 : p.Coprime 3 := Nat.coprime_comm.mp ((by decide : Nat.Prime 3).coprime_iff_not_dvd.2 (by omega))
  have h2 : (p-1).Coprime 3 := Nat.coprime_comm.mp ((by decide : Nat.Prime 3).coprime_iff_not_dvd.2 (by omega))
  let : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply Nat.Coprime.pow_left_bijective
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ hp]
  exact (h1.pow_left _).mul_left h2

theorem unit_cube_unique {p : ℕ} (hp : p.Prime) (h : p%3=2) (k : ℕ)
    {a : ZMod (p^(k+1))} (ha : IsUnit a) : ∃! x, x^3=a := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,hv⟩ := (units_cube_bijective hp h k).2 u
  change v^3=u at hv
  have ev := congrArg Units.val hv
  refine ⟨v,ev,?_⟩
  intro y hy
  obtain ⟨w,rfl⟩ := (isUnit_pow_iff (by decide : 3≠0)).mp (hy ▸ u.isUnit)
  have hw : w^3 = v^3 := by apply Units.ext; exact hy.trans ev.symm
  exact congrArg Units.val ((units_cube_bijective hp h k).1 hw)

private theorem cube_injective {p : ℕ} (hp : p.Prime) (h : p%3=2) :
    Function.Injective (fun x : ZMod p => x^3) := by
  let : Fact p.Prime := ⟨hp⟩
  intro x y eq
  change x^3=y^3 at eq
  by_cases hy : y=0
  · rw [hy] at eq ⊢
    exact pow_eq_zero_iff (by decide : 3≠0) |>.mp (by simpa using eq)
  have hx : x≠0 := by rintro rfl; exact pow_ne_zero 3 hy (by simpa using eq.symm)
  have hcop : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
    exact Nat.coprime_comm.mp ((by decide : Nat.Prime 3).coprime_iff_not_dvd.2 (by omega))
  have hi := (Nat.Coprime.pow_left_bijective (G:=(ZMod p)ˣ) hcop).1
  let u := (isUnit_iff_ne_zero.mpr hx).unit
  let v := (isUnit_iff_ne_zero.mpr hy).unit
  have ee : u^3=v^3 := Units.ext (by simpa [u,v] using eq)
  exact congrArg Units.val (hi ee)

private theorem unit_reduction {p : ℕ} (hp : p.Prime) (x : ZMod (p^3)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p (by decide : 3≠0)) (ZMod p) x ≠ 0 := by
  let : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hx := ZMod.natCast_zmod_val x
  nth_rw 1 [← hx]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)]
  conv_rhs => rw [← hx,map_natCast]
  exact (not_congr (ZMod.natCast_eq_zero_iff x.val p)).symm

private theorem residual_unit {p : ℕ} (hp : p.Prime) (h : p%3=2) (y z : ZMod (p^3)) :
    IsUnit (-(y^3+z^3)) ↔ IsUnit (y+z) := by
  rw [unit_reduction hp,unit_reduction hp]
  simp only [map_neg,map_add,map_pow,neg_ne_zero]
  apply not_congr
  constructor
  · intro he
    let φ := ZMod.castHom (dvd_pow_self p (by decide : 3≠0)) (ZMod p)
    change (φ y)^3+(φ z)^3=0 at he
    change φ y + φ z = 0
    have eq := cube_injective hp h (a₁:=φ y) (a₂:=-(φ z)) (by change (φ y)^3=(-(φ z))^3; linear_combination he)
    linear_combination eq
  · intro he
    rw [eq_neg_of_add_eq_zero_left he]
    ring

private theorem nonunit_cube {p : ℕ} (hp : p.Prime) {x : ZMod (p^3)} (hx : ¬IsUnit x) : x^3=0 := by
  let : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have e := ZMod.natCast_zmod_val x
  rw [← e,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide),not_not] at hx
  obtain ⟨k,hk⟩ := hx
  rw [← e,hk,Nat.cast_mul,mul_pow,← Nat.cast_pow,ZMod.natCast_self,zero_mul]

abbrev Triple (p : ℕ) := {w : ZMod (p^3) × ZMod (p^3) × ZMod (p^3) // w.1^3+w.2.1^3+w.2.2^3=0}

section
variable {p : ℕ} (hp : p.Prime) (h : p%3=2)
local notation "R" => ZMod (p^3)
local notation "N" => {x : R // ¬IsUnit x}
local notation "T" => Triple p

private noncomputable def root (a : R) (ha : IsUnit a) : R :=
  (unit_cube_unique hp h 2 ha).choose

private theorem root_spec (a : R) (ha : IsUnit a) : (root hp h a ha)^3=a :=
  (unit_cube_unique hp h 2 ha).choose_spec.1

private theorem root_unit (a : R) (ha : IsUnit a) : IsUnit (root hp h a ha) :=
  (isUnit_pow_iff (by decide : 3≠0)).mp (by rw [root_spec]; exact ha)

include hp in
private theorem residual_second (x : N) (z : Rˣ) : IsUnit (-((x:R)^3+(z:R)^3)) := by
  rw [nonunit_cube hp x.property,zero_add]
  exact (z.isUnit.pow 3).neg

private noncomputable def param : (R × Rˣ) ⊕ ((N × Rˣ) ⊕ (N × N × N)) → T
  | .inl (y,d) =>
    let z := (d:R)-y
    let a := -(y^3+z^3)
    have ha : IsUnit a := (residual_unit hp h y z).2 (by simp [z])
    ⟨(root hp h a ha,y,z),by change (root hp h a ha)^3+y^3+z^3=0; rw [root_spec]; dsimp [a]; ring⟩
  | .inr (.inl (x,z)) =>
    let a := -((x:R)^3+(z:R)^3)
    have ha : IsUnit a := residual_second hp x z
    ⟨(x,root hp h a ha,z),by change (x:R)^3+(root hp h a ha)^3+(z:R)^3=0; rw [root_spec]; dsimp [a]; ring⟩
  | .inr (.inr (x,y,z)) =>
    ⟨(x,y,z),by change (x:R)^3+(y:R)^3+(z:R)^3=0; simp [nonunit_cube hp x.2,nonunit_cube hp y.2,nonunit_cube hp z.2]⟩

private theorem param_bijective : Function.Bijective (param hp h) := by
  constructor
  · intro s t e
    have he := congrArg Subtype.val e
    rcases s with ⟨y,d⟩ | (⟨x,z⟩ | ⟨x,y,z⟩) <;>
      rcases t with ⟨y',d'⟩ | (⟨x',z'⟩ | ⟨x',y',z'⟩) <;>
      simp only [param,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at he ⊢
    · exact ⟨he.2.1,Units.ext (by linear_combination he.2.1+he.2.2)⟩
    · exact (x'.property (he.1 ▸ root_unit hp h _ _)).elim
    · exact (x'.property (he.1 ▸ root_unit hp h _ _)).elim
    · exact (x.property (he.1.symm ▸ root_unit hp h _ _)).elim
    · exact ⟨Subtype.ext he.1,Units.ext he.2.2⟩
    · exact (z'.property (he.2.2 ▸ z.isUnit)).elim
    · exact (x.property (he.1.symm ▸ root_unit hp h _ _)).elim
    · exact (z.property (he.2.2.symm ▸ z'.isUnit)).elim
    · exact ⟨Subtype.ext he.1,Subtype.ext he.2.1,Subtype.ext he.2.2⟩
  · rintro ⟨⟨x,y,z⟩,eq⟩
    change x^3+y^3+z^3=0 at eq
    by_cases hx : IsUnit x
    · have he : x^3 = -(y^3+z^3) := by linear_combination eq
      have hr := he ▸ hx.pow 3
      have hd := (residual_unit hp h y z).mp hr
      refine ⟨.inl (y,hd.unit),Subtype.ext ?_⟩
      simp only [param,IsUnit.unit_spec,add_sub_cancel_left,Prod.mk.injEq,and_true]
      exact (unit_cube_unique hp h 2 hr).unique (root_spec hp h _ _) he
    by_cases hz : IsUnit z
    · have he : y^3 = -(x^3+z^3) := by linear_combination eq
      have hr := residual_second hp ⟨x,hx⟩ hz.unit
      refine ⟨.inr (.inl (⟨x,hx⟩,hz.unit)),Subtype.ext ?_⟩
      simp only [param,IsUnit.unit_spec,Prod.mk.injEq,true_and,and_true]
      exact (unit_cube_unique hp h 2 hr).unique (root_spec hp h _ _) he
    · have hy : ¬IsUnit y := by
        intro hu
        rw [nonunit_cube hp hx,nonunit_cube hp hz,zero_add,add_zero] at eq
        let : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hgt := hp.one_lt
        have : Nontrivial R := ZMod.nontrivial_iff.2 (by nlinarith [Nat.one_lt_pow (by decide : 3≠0) hgt])
        exact not_isUnit_zero (M₀:=R) (eq ▸ hu.pow 3)
      exact ⟨.inr (.inr (⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩)),rfl⟩

include hp in
private theorem card_nonunits : Nat.card N = p^2 := by
  let : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let E : Rˣ ≃ {x : R // IsUnit x} := ⟨fun u => ⟨u,u.isUnit⟩,fun x => x.2.unit,
    fun x => Units.ext x.isUnit.unit_spec, fun x => Subtype.ext x.2.unit_spec⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,← Fintype.card_congr E,
    ZMod.card_units_eq_totient,ZMod.card,Nat.totient_prime_pow_succ hp 2]
  have e : p^2*(p-1)+p^2=p^3 := by
    rw [← Nat.mul_succ,show (p-1).succ=p by have := hp.one_le; omega,pow_succ p 2]
  omega

include hp h in
/-- All congruence classes modulo p³ with zero sum of three cubes, which
is the congruence imposed by any integral target p³n. -/
theorem local_total : Nat.card T + p^4 = 2*p^6 := by
  let : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hN := card_nonunits hp
  let U := Nat.card Rˣ
  have hu : U + p^2 = p^3 := by
    dsimp [U]
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ hp 2,
      ← Nat.mul_succ,show (p-1).succ=p by have := hp.one_le; omega,pow_succ p 2]
  have e := Nat.card_congr (Equiv.ofBijective (param hp h) (param_bijective hp h))
  rw [← e]
  simp only [Nat.card_sum,Nat.card_prod,hN,Nat.card_zmod]
  change p^3*U + (p^2*U+p^2*(p^2*p^2)) + p^4=2*p^6
  zify at hu ⊢
  linear_combination ((p:ℤ)^3+(p:ℤ)^2)*hu

include hp in
/-- Triples in which every coordinate is divisible by p map bijectively
to the all-nonunit subset of solutions modulo p³. -/
theorem local_imprimitive :
    Nat.card {w : T // ¬IsUnit w.1.1 ∧ ¬IsUnit w.1.2.1 ∧ ¬IsUnit w.1.2.2} = p^6 := by
  let E : (N × N × N) ≃ {w : T // ¬IsUnit w.1.1 ∧ ¬IsUnit w.1.2.1 ∧ ¬IsUnit w.1.2.2} :=
    { toFun := fun ⟨x,y,z⟩ => ⟨⟨(x,y,z),by
        change (x:R)^3+(y:R)^3+(z:R)^3=0
        simp [nonunit_cube hp x.2,nonunit_cube hp y.2,nonunit_cube hp z.2]⟩,x.2,y.2,z.2⟩
      invFun := fun w => (⟨w.1.1.1,w.2.1⟩,⟨w.1.1.2.1,w.2.2.1⟩,⟨w.1.1.2.2,w.2.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr E,Nat.card_prod,Nat.card_prod,card_nonunits hp]
  ring

include hp h in
/-- At this local precision, more than half of the classes on p³n reduce
to the all-zero point modulo p. -/
theorem local_majority :
    Nat.card T < 2 * Nat.card {w : T // ¬IsUnit w.1.1 ∧ ¬IsUnit w.1.2.1 ∧ ¬IsUnit w.1.2.2} := by
  rw [local_imprimitive hp]
  have e := local_total hp h
  have hp4 : 0 < p^4 := pow_pos hp.pos _
  omega

end

section Global
abbrev Coordinates := ℤ × ℤ × ℤ

def integralBox (n B : ℤ) : Finset Coordinates :=
  let I := Finset.Icc (-B) B
  (I ×ˢ (I ×ˢ I)).filter fun w => w.1^3+w.2.1^3+w.2.2^3=n

def multiple (p : ℤ) (w : Coordinates) := p ∣ w.1 ∧ p ∣ w.2.1 ∧ p ∣ w.2.2

private def scale (p : ℤ) (w : Coordinates) : Coordinates :=
  (p*w.1,p*w.2.1,p*w.2.2)

private theorem scale_injective {p : ℤ} (hp : 0 < p) : Function.Injective (scale p) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ e
  simpa [scale,hp.ne'] using e

/-- Exact global counterparts of the imprimitive local classes on any
cube twist at matched height. Each one comes from an integral point at n. -/
theorem global_multiple (n B : ℤ) {p : ℤ} (hp : 0 < p) :
    ((integralBox (p^3*n) (p*B)).filter (multiple p)).card=(integralBox n B).card := by
  classical
  have he : (integralBox (p^3*n) (p*B)).filter (multiple p) =
      (integralBox n B).image (scale p) := by
    ext ⟨x,y,z⟩
    simp only [integralBox,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_image,multiple]
    constructor
    · rintro ⟨⟨⟨hx,hy,hz⟩,eq⟩,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
      refine ⟨(a,b,c),⟨⟨?_,?_,?_⟩,?_⟩,rfl⟩
      · simpa [← mul_neg,mul_le_mul_iff_right₀ hp] using hx
      · simpa [← mul_neg,mul_le_mul_iff_right₀ hp] using hy
      · simpa [← mul_neg,mul_le_mul_iff_right₀ hp] using hz
      · apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne')
        linear_combination eq
    · rintro ⟨⟨a,b,c⟩,⟨⟨ha,hb,hc⟩,eq⟩,he⟩
      simp only [scale,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩
      · simpa [scale,← mul_neg,mul_le_mul_iff_right₀ hp] using ha
      · simpa [scale,← mul_neg,mul_le_mul_iff_right₀ hp] using hb
      · simpa [scale,← mul_neg,mul_le_mul_iff_right₀ hp] using hc
      · dsimp at eq; linear_combination p^3*eq
  rw [he,Finset.card_image_of_injective _ (scale_injective hp)]

open scoped BigOperators in
/-- A positive aggregate excess over solutions with a coordinate prime
to the twisting prime suffices to represent the fixed target. -/
theorem of_twist_excess (n B : ℤ) (P : Finset ℤ) (hP : ∀ p ∈ P, 0 < p)
    (h : (∑ p ∈ P, ((integralBox (p^3*n) (p*B)).filter fun w => ¬multiple p w).card) <
      ∑ p ∈ P, (integralBox (p^3*n) (p*B)).card) :
    ∃ x y z : ℤ, n=x^3+y^3+z^3 := by
  classical
  by_contra hn
  have hnone : integralBox n B=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y,z⟩ hx
    exact hn ⟨x,y,z,(Finset.mem_filter.mp hx).2.symm⟩
  have each (p : ℤ) (hp : p∈P) := global_multiple n B (hP p hp)
  have same (p : ℤ) (hp : p∈P) : ((integralBox (p^3*n) (p*B)).filter fun w => ¬multiple p w).card =
      (integralBox (p^3*n) (p*B)).card := by
    have e := Finset.card_filter_add_card_filter_not (s:=integralBox (p^3*n) (p*B)) (multiple p)
    rw [each p hp,hnone,Finset.card_empty,zero_add] at e
    exact e
  exact (ne_of_lt h) (Finset.sum_congr rfl same)
end Global

end ThreeCubesResearch.PrimeTwistDensity
