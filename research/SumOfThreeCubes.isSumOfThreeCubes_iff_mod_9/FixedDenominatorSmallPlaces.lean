import RamifiedParityContent
import FixedDenominatorPrimeDirection

/-! Tangent directions of cubic value exactly divisible by three for an
all-unit source, and the old denominator's admissible residue choice. -/
namespace ThreeCubesResearch.FixedDenominatorSmallPlaces
open CubeDescentFamily RamifiedParityContent

theorem three_unit_direction (a b c t : ℤ) (ha : ¬(3:ℤ)∣a) (hb : ¬(3:ℤ)∣b)
    (hc : ¬(3:ℤ)∣c) (tt : (t:ZMod 3)=1) : (total (vector a b c t):ZMod 9)=3 := by
  let f : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3∣9) (ZMod 3)
  have table : ∀ a b c t : ZMod 9, f a≠0 → f b≠0 → f c≠0 → f t=1 →
    (b^2)^3+(-(a^2+t*c^2))^3+(t*b^2)^3=3 := by
    dsimp [f]
    decide +kernel
  have red (x : ℤ) : f (x:ZMod 9)=(x:ZMod 3) := map_intCast ..
  have off (x : ℤ) (h : ¬(3:ℤ)∣x) : f (x:ZMod 9)≠0 :=
    red x ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).not.mpr h
  change (((b^2)^3+(-(a^2+t*c^2))^3+(t*b^2)^3:ℤ):ZMod 9)=3
  push_cast
  exact table a b c t (off _ ha) (off _ hb) (off _ hc) ((red t).trans tt)

theorem tangent_three (a b c : ℤ) (ha : ¬(3:ℤ)∣a) (hb : ¬(3:ℤ)∣b)
    (hc : ¬(3:ℤ)∣c) :
    ∃ V : Vector, polar ![a,b,c] V=0 ∧ polar V ![a,b,c]≠0 ∧ (total V:ZMod 9)=3 := by
  let B (t : ℤ) := polar (vector a b c t) ![a,b,c]
  have form (t : ℤ) : B t=(b^2)^2*a+(-(a^2+t*c^2))^2*b+(t*b^2)^2*c := rfl
  have rel : 16*B 4-11*B 1-5*B 7=36*b*a^2*c^2 := by rw [form,form,form];ring
  have not_zero {x : ℤ} (hx : ¬(3:ℤ)∣x) : x≠0 := fun h => hx (h ▸ dvd_zero _)
  have nz : 36*b*a^2*c^2≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (not_zero hb))
    (pow_ne_zero _ (not_zero ha))) (pow_ne_zero _ (not_zero hc))
  have hit : B 1≠0 ∨ B 4≠0 ∨ B 7≠0 := by
    by_contra! bad
    rw [bad.1,bad.2.1,bad.2.2] at rel
    apply nz
    linarith
  have take (t : ℤ) (ht : (t:ZMod 3)=1) (hn : B t≠0) :
      ∃ V : Vector, polar ![a,b,c] V=0 ∧ polar V ![a,b,c]≠0 ∧ (total V:ZMod 9)=3 :=
    ⟨vector a b c t,tangent ..,hn,three_unit_direction a b c t ha hb hc ht⟩
  rcases hit with h | h | h
  · exact take 1 (by decide) h
  · exact take 4 (by decide) h
  · exact take 7 (by decide) h

/-- Local target residue with an active derivative at a 3-unit coordinate.
The unit polar refers to the old input's two 3-unit slots. -/
theorem old_three_seed (n : ZMod 9) (ad4 : n≠4) (ad5 : n≠5) :
    ∃ x y z : ZMod 9, x^3+y^3+z^3=n ∧
      ZMod.castHom (by decide : 3∣9) (ZMod 3) (x+y)≠0 := by
  revert n
  decide +kernel

#print axioms three_unit_direction
#print axioms tangent_three
#print axioms old_three_seed
end ThreeCubesResearch.FixedDenominatorSmallPlaces
