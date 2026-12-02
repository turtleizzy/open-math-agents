import HBMTranslatedRootMultiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Reduced root labels when a common coordinate factor is removed in
the Möbius sum. The lost labels cost at most a divisor-function power. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedStrippedRoots
open scoped Classical
open Finset PrimeDenominatorForms HBMTranslatedRootMultiplicity

def reduce (g : ℕ) (L : ℕ×ℕ) : ℕ×ℕ := (L.1/g,L.2%(L.1/g))

/-- Multiplying both coordinates by m changes a line's modulus q to
q/gcd(q,m). This is exact even at non-squarefree q. -/
theorem strip_line {q m r : ℕ} (qp : 0<q) (x y : ℤ) :
    (m:ℤ)*x ≡ (r:ℤ)*((m:ℤ)*y) [ZMOD (q:ℤ)] ↔
    x ≡ (r:ℤ)*y [ZMOD ((q/(Nat.gcd q m):ℕ):ℤ)] := by
  let g := Nat.gcd q m
  have gn : g∣q := Nat.gcd_dvd_left ..
  have gm : g∣m := Nat.gcd_dvd_right ..
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ qp
  constructor
  · intro h
    have eq := Int.ModEq.cancel_left_div_gcd (by exact_mod_cast qp : 0<(q:ℤ))
      (show (m:ℤ)*x ≡ (m:ℤ)*(r*y) [ZMOD (q:ℤ)] from by simpa only [mul_left_comm] using h)
    simpa only [Int.gcd_natCast_natCast,Int.natCast_ediv] using eq
  · intro h
    obtain ⟨f,hf⟩ := gm
    let hq := q/g
    have eqq : q=g*hq := (Nat.mul_div_cancel' gn).symm
    change x ≡ (r:ℤ)*y [ZMOD (hq:ℤ)] at h
    have u : (g:ℤ)*((f:ℤ)*x) ≡ (g:ℤ)*((f:ℤ)*(r*y)) [ZMOD (g:ℤ)*(hq:ℤ)] := (h.mul_left (f:ℤ)).mul_left'
    rw [eqq] at ⊢
    simp only [Nat.cast_mul]
    rw [hf]
    push_cast
    convert u using 1 <;> ring

/-- Fix the removed factor g, the reduced modulus and the reduced residue.
The number of original squarefree root lines above that label is ≤τ(g)². -/
theorem fiber (a b c d : ℤ) (lines : Finset (ℕ×ℕ)) (g h r : ℕ)
    (sq : Squarefree (g*h)) (ha : IsUnit (a:ZMod g))
    (good : ∀ L∈lines,L.1=g*h ∧ L.2<g*h ∧
      ((g*h:ℕ):ℤ)∣form a b c d L.2 1 ∧ L.2%h=r) :
    lines.card≤g.divisors.card^2 := by
  have cg := (Nat.squarefree_mul_iff.1 sq).1
  have sg := (Nat.squarefree_mul_iff.1 sq).2.1
  let : NeZero g := ⟨sg.ne_zero⟩
  let tag (i : lines) : {t : ZMod g // poly a b c d t=0} :=
    ⟨(i.val.2:ZMod g),by
      have dv : (g:ℤ)∣form a b c d i.val.2 1 :=
        (show (g:ℤ)∣((g*h:ℕ):ℤ) by push_cast; exact dvd_mul_right ..).trans (good i.val i.2).2.2.1
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 dv
      simpa [form,poly] using e⟩
  have inj : Function.Injective tag := by
    intro i j eq
    have ii := good i.val i.2
    have jj := good j.val j.2
    have e : (i.val.2:ZMod g)=(j.val.2:ZMod g) := congrArg Subtype.val eq
    have em := (ZMod.natCast_eq_natCast_iff ..).1 e
    have es : i.val.2 ≡ j.val.2 [MOD h] := ii.2.2.2.trans jj.2.2.2.symm
    have total := (Nat.modEq_and_modEq_iff_modEq_mul cg).1 ⟨em,es⟩
    apply Subtype.ext
    apply Prod.ext (ii.1.trans jj.1.symm)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ii.2.1,Nat.mod_eq_of_lt jj.2.1] using total
  have cnt := (Nat.card_le_card_of_injective tag inj).trans (root_count sg a b c d ha)
  rw [←Fintype.card_coe]
  exact (Nat.card_eq_fintype_card (α:=lines)) ▸ cnt
#print axioms strip_line
#print axioms fiber
end ThreeCubesResearch.HBMTranslatedStrippedRoots
