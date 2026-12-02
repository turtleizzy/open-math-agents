import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod

/-! Tangent lines to nonflex points on the Fermat cubic contain no rational
flex over any field in which 2 is not a cube. -/
namespace ThreeCubesResearch.NonflexTangentReduction

private theorem first {K : Type*} [Field K] {a b c x y z : K}
    (two : ∀ k : K, k^3≠2) (ha : a≠0) (hc : c≠0)
    (center : a^3+b^3+c^3=0) (point : x^3+y^3+z^3=0)
    (line : a^2*x+b^2*y+c^2*z=0) (prim : x≠0 ∨ y≠0 ∨ z≠0) : x≠0 := by
  intro hx
  subst x
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add,mul_zero] at point line
  have hz : z≠0 := by
    intro h
    have hy : y^3=0 := by simpa [h] using point
    have hy' : y=0 := (pow_eq_zero_iff (by decide : 3≠0)).1 hy
    rcases prim with v|v|v <;> contradiction
  have eq : b^2*y= -(c^2*z) := by linear_combination line
  have cube := congrArg (fun v : K => v^3) eq
  change (b^2*y)^3=(-(c^2*z))^3 at cube
  have prod : ((b^3-c^3)*(b^3+c^3))*z^3=0 := by linear_combination b^6*point - cube
  have e := (mul_eq_zero.mp prod).resolve_right (pow_ne_zero 3 hz)
  have en : b^3+c^3≠0 := by
    intro h
    apply pow_ne_zero 3 ha
    linear_combination center - h
  have bc := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right en)
  apply two (-a/c)
  field_simp
  linear_combination -center + bc

theorem tangent_nonflex {K : Type*} [Field K] {a b c x y z : K}
    (two : ∀ k : K, k^3≠2) (abc : a*b*c≠0) (center : a^3+b^3+c^3=0)
    (point : x^3+y^3+z^3=0) (line : a^2*x+b^2*y+c^2*z=0)
    (prim : x≠0 ∨ y≠0 ∨ z≠0) : x*y*z≠0 := by
  have ha : a≠0 := by intro v; simp [v] at abc
  have hb : b≠0 := by intro v; simp [v] at abc
  have hc : c≠0 := by intro v; simp [v] at abc
  have hx := first two ha hc center point line prim
  have hy := first (a:=b) (b:=c) (c:=a) (x:=y) (y:=z) (z:=x) two hb ha
    (by linear_combination center) (by linear_combination point) (by linear_combination line) (by tauto)
  have hz := first (a:=c) (b:=a) (c:=b) (x:=z) (y:=x) (z:=y) two hc hb
    (by linear_combination center) (by linear_combination point) (by linear_combination line) (by tauto)
  exact mul_ne_zero (mul_ne_zero hx hy) hz

theorem noncube_nineteen : ∀ k : ZMod 19, k^3≠2 := by decide

set_option maxHeartbeats 1000000 in
/-- An integral-coordinate formulation usable on every tangent plane when the target
    is divisible by 19. The primitivity assumption only concerns reduction at 19. -/
theorem tangent_at_nineteen {n a b c e x y z d : ℤ} (hn : (19:ℤ)∣n)
    (abc : ¬(19:ℤ)∣a*b*c) (center : a^3+b^3+c^3=n*e^3)
    (point : x^3+y^3+z^3=n*d^3) (line : a^2*x+b^2*y+c^2*z=n*e^2*d)
    (prim : ¬(19:ℤ)∣x ∨ ¬(19:ℤ)∣y ∨ ¬(19:ℤ)∣z) : ¬(19:ℤ)∣x*y*z := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hn' := (ZMod.intCast_zmod_eq_zero_iff_dvd n 19).2 hn
  have hcenter := congrArg (Int.castRingHom (ZMod 19)) center
  have hpoint := congrArg (Int.castRingHom (ZMod 19)) point
  have hline := congrArg (Int.castRingHom (ZMod 19)) line
  simp only [map_mul,map_pow,map_add,Int.coe_castRingHom,hn',zero_mul] at hcenter hpoint hline
  have habc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).not.mpr abc
  push_cast at habc
  have h := tangent_nonflex (K:=ZMod 19) (a:=(a:ZMod 19)) (b:=(b:ZMod 19)) (c:=(c:ZMod 19))
    (x:=(x:ZMod 19)) (y:=(y:ZMod 19)) (z:=(z:ZMod 19)) noncube_nineteen habc hcenter hpoint hline (by
    have unit (w : ℤ) (v : ¬(19:ℤ)∣w) : (w:ZMod 19)≠0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd w 19).not.mpr v
    rcases prim with h|h|h
    · exact .inl (unit _ h)
    · exact .inr (.inl (unit _ h))
    · exact .inr (.inr (unit _ h)))
  intro dz
  apply h
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).2 dz

/-- Cubic residue characters of cyclic coordinate pairs agree up to the constant r. -/
theorem cyclic_character {K : Type*} [CommRing K] (r x y z : K)
    (cycl : r^2+r+1=0) (on_curve : x^3+y^3+z^3=0) :
    (x+r*y)*(y+r^2*z)*(x+r^2*y+z)^3 = r*(x+r^2*y)*(y+r*z)*(x+r*y+z)^3 := by
  grind

theorem nontrivial_character_19 : ∀ a b : ZMod 19,
    a*b≠0 → a^3+b^3+1=0 → (a+7*b)^6≠(a+11*b)^6 := by decide +kernel

theorem nontrivial_character_37 : ∀ a b : ZMod 37,
    a*b≠0 → a^3+b^3+1=0 → (a+10*b)^12≠(a+26*b)^12 := by decide +kernel

theorem point_114 : (13:ℤ)^3+14^3+27^3=114*6^3 ∧ ¬(19:ℤ)∣13*14*27 := ⟨by norm_num,by decide⟩

#print axioms tangent_nonflex
#print axioms tangent_at_nineteen
#print axioms noncube_nineteen
#print axioms cyclic_character
#print axioms nontrivial_character_19
#print axioms nontrivial_character_37
#print axioms point_114
end ThreeCubesResearch.NonflexTangentReduction
