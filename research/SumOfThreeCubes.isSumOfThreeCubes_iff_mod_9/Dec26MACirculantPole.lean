import Dec26MACirculantContent
import Mathlib.FieldTheory.Finite.Basic

/-! The Hesse incidence of an integral solution at a level (3m), with
(m) a 3-unit, has a mandatory denominator at 3. The approximation to the
point at infinity has an exact order given by a pair of integer units. -/
namespace ThreeCubesResearch.Circulant

set_option maxHeartbeats 2000000 in
theorem z_table : ∀ X Y Z : ZMod 9, 3*(X^3+Y^3+Z^3)=0 →
    X^3+Y^3+Z^3≠0 → X^3+Y^3+Z^3=3*Z := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem pole_table : ∀ P Q Z t : ZMod 9, 3*Z≠0 →
    P^3+Q^3+3*Z*P*Q*t=3*Z*t^3 →
    3*t=0 ∧ 3*(P+Q)=0 ∧ (3*(P*Q)≠0 ∨ (3*P=0 ∧ 3*Q=0)) := by
  decide +kernel

theorem dvd_three (x : ℤ) : 3∣x ↔ (3:ZMod 9)*x=0 := by
  rw [show (3:ZMod 9)=((3:ℤ):ZMod 9) by norm_num,←Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

variable {X Y Z m P Q t : ℤ}

theorem z_mod (hm : ¬3∣m) (hs : X^3+Y^3+Z^3=3*m) : 3∣m-Z ∧ ¬3∣Z := by
  have h := congrArg (fun x : ℤ => (x:ZMod 9)) hs
  rw [dvd_three] at hm
  push_cast at h
  have h' := z_table X Y Z (by rw [h,←mul_assoc,show (3:ZMod 9)*3=0 by decide,zero_mul])
    (by rw [h];exact hm)
  have h'' : 3∣m-Z := by
    rw [dvd_three,Int.cast_sub,mul_sub,←h,h',sub_self]
  exact ⟨h'',by rw [←dvd_three] at hm;omega⟩

theorem pole_div (hm : ¬3∣m) (hs : X^3+Y^3+Z^3=3*m)
    (hp : P^3+Q^3+3*Z*P*Q*t=3*m*t^3) (hg : ¬(3∣P ∧ 3∣Q ∧ 3∣t)) :
    3∣t ∧ 3∣P+Q ∧ ¬3∣P*Q := by
  obtain ⟨hz,hn⟩ := z_mod hm hs
  rw [dvd_three,Int.cast_sub,mul_sub,sub_eq_zero] at hz
  rw [dvd_three] at hn
  have h := congrArg (fun x : ℤ => (x:ZMod 9)) hp
  push_cast at h
  rw [hz] at h
  simp only [dvd_three,Int.cast_mul,Int.cast_add] at hg ⊢
  obtain ⟨ht,hb,hg'⟩ := pole_table P Q Z t hn h
  exact ⟨ht,hb,hg'.resolve_right fun h => hg ⟨h.1,h.2,ht⟩⟩

#print axioms z_table
#print axioms pole_table
#print axioms dvd_three
#print axioms z_mod
#print axioms pole_div
end ThreeCubesResearch.Circulant
