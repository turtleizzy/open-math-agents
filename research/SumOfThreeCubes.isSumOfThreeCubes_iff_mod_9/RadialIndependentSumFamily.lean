import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two independent rational inputs add to an integral point on an explicit
family of squarefree levels. The local independence and rational additions
below use the short Weierstrass chord coordinates. -/
namespace ThreeCubesResearch.RadialIndependentSumFamily

def level {R : Type*} [CommRing R] (b d : R) : R :=
  6*(b^2+2*d^2)*(7*b^2-61*b*d-14*d^2)*(19*b^2-35*b*d-38*d^2)

def first {R : Type*} [CommRing R] (b d : R) : R×R×R :=
  let g:=b^2+2*d^2
  let k:=18*(b^2-2*d^2)+39*b*d
  (-g+k,-g-k,14*g)

def second {R : Type*} [CommRing R] (b d : R) : R×R×R :=
  (20*b^2-38*d^2-72*b*d,-19*b^2+40*d^2+72*b*d,-7*(b^2+2*d^2))

def value {R : Type*} [CommRing R] (p : R×R×R) : R := p.1^3+p.2.1^3+p.2.2^3

theorem same_level {R : Type*} [CommRing R] (b d : R) :
    value (first b d) = level b d ∧ value (second b d)=level b d ∧
    (first b d).2.2 = -7*((first b d).1+(first b d).2.1) ∧
    (second b d).2.2 = -7*((second b d).1+(second b d).2.1) := by
  simp only [first,second,value,level]; constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]

theorem hessian_boundary {F : Type*} [Field F] {s w K : F} (four : (4:F)≠0)
    (kn : K≠0) (pt : s≠0 ∨ w≠0) (pole : s*(K*s^2+3*w^2)=0) : w^2-K*s^2≠0 := by
  intro bad
  rcases mul_eq_zero.mp pole with hs|h
  · subst s; simp at bad; simp [bad] at pt
  · have gap : (4:F)*K*s^2=0 := by linear_combination h-3*bad
    have hs := (mul_eq_zero.mp gap).resolve_left (mul_ne_zero four kn)
    have sz : s=0 := by simpa using hs
    subst s; simp at bad; simp [bad] at pt

def tangent {F : Type*} [Field F] (p : F×F) : F×F :=
  let m:=3*p.1^2/(2*p.2)
  let x:=m^2-2*p.1
  (x,m*(p.1-x)-p.2)

def chord {F : Type*} [Field F] (p q : F×F) : F×F :=
  let m:=(q.2-p.2)/(q.1-p.1)
  let x:=m^2-p.1-q.1
  (x,m*(p.1-x)-p.2)

def shortPoint (n : ℚ) (p : ℚ×ℚ×ℚ) : ℚ×ℚ :=
  (12*n/(p.1+p.2.1),36*n*(p.1-p.2.1)/(p.1+p.2.1))

def affinePoint (n : ℚ) (p : ℚ×ℚ) : ℚ×ℚ×ℚ :=
  let s:=12*n/p.1
  let w:=p.2/(3*p.1)
  ((s+w)/2,(s-w)/2,-7*s)

theorem exact_addition :
    let h:= shortPoint 798 (first 1 0)
    let q:= shortPoint 798 (second 1 0)
    let p:=tangent h
    let r:=chord q (p.1,-p.2)
    affinePoint 798 p=(107977/5052,-104521/5052,-2016/421) ∧
    affinePoint 798 r=(10674428/100933,-10672027/100933,-2401/14419) ∧
    chord p r=q ∧ h.2≠0 ∧ q.1≠p.1 ∧ p.1≠r.1 := by
  norm_num [shortPoint,affinePoint,first,second,tangent,chord]

theorem old_denominators :
    (5052:ℕ)=2^2*3*421 ∧ (100933:ℕ)=7*14419 ∧
    Nat.Coprime 107977 5052 ∧ Nat.Coprime 10674428 100933 ∧ Nat.Coprime 5052 100933 := by decide

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def thirteen (p : ZMod 43×ZMod 43) : ZMod 43×ZMod 43 :=
  let p2:=tangent p
  let p4:=tangent p2
  let p8:=tangent p4
  chord (chord p8 p4) p

def ordinary (p : ZMod 43×ZMod 43) : Prop :=
  let p2:=tangent p
  let p4:=tangent p2
  let p8:=tangent p4
  p.2≠0 ∧ p2.2≠0 ∧ p4.2≠0 ∧ p8.1≠p4.1 ∧ (chord p8 p4).1≠p.1

instance (p) : Decidable (ordinary p) := by unfold ordinary; infer_instance

theorem independent_residues :
    let n:ZMod 43:=798
    let h:ZMod 43×ZMod 43:=(12*n/(-2:ZMod 43),36*n*36/(-2:ZMod 43))
    let q:ZMod 43×ZMod 43:=(12*n,36*n*39)
    ordinary h ∧ ordinary q ∧ thirteen h=(9,0) ∧ thirteen q=(23,0) ∧
    (9:ZMod 43)^3+432*1371*n^2=0 ∧ (23:ZMod 43)^3+432*1371*n^2=0 ∧
    (9:ZMod 43)≠23 := by decide +kernel

end ThreeCubesResearch.RadialIndependentSumFamily
#print axioms ThreeCubesResearch.RadialIndependentSumFamily.same_level
#print axioms ThreeCubesResearch.RadialIndependentSumFamily.hessian_boundary
#print axioms ThreeCubesResearch.RadialIndependentSumFamily.exact_addition
#print axioms ThreeCubesResearch.RadialIndependentSumFamily.old_denominators
#print axioms ThreeCubesResearch.RadialIndependentSumFamily.independent_residues
