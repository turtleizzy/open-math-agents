import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Trace identities and the denominator-independent local obstruction for
the two nontrivial Eisenstein unit classes in the pair-sum-one family. -/
namespace ThreeCubesResearch.Dec26AnalyticEisensteinObstruction

def realCube {R : Type*} [CommRing R] (a b : R) : R := a^3+b^3-3*a*b^2
def imagCube {R : Type*} [CommRing R] (a b : R) : R := 3*a*b*(a-b)
def rotated {R : Type*} [CommRing R] (a b : R) : R := -(realCube a b)-imagCube a b

theorem ordinary_trace {R : Type*} [CommRing R] (a b : R) :
    2*realCube a b-imagCube a b=(a+b)*(2*a-b)*(a-2*b) := by
  unfold realCube imagCube
  ring

theorem other_rotation {R : Type*} [CommRing R] (a b : R) :
    -realCube a b+2*imagCube a b=rotated (a-b) (-b) := by
  unfold rotated realCube imagCube
  ring

private theorem parity (a b : ZMod 2) : (a+b)*(2*a-b)*(a-2*b)=0 := by
  revert a b
  decide +kernel

theorem ordinary_even (a b : ℤ) : 2 ∣ 2*realCube a b-imagCube a b := by
  rw [ordinary_trace]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  exact parity _ _

private theorem mod_twentyseven : ∀ a b : ZMod 27, rotated a b=0 →
    9*a=0 ∧ 9*b=0 := by
  set_option maxRecDepth 10000 in
    decide +kernel

private theorem mod_nine : ∀ a b e D : ZMod 9,
    (D=2 ∨ D=7) → 3*e≠0 → rotated a b≠D*e^3 := by
  set_option maxRecDepth 20000 in
    decide +kernel

private theorem extract {a b : ℤ} (h : 27∣rotated a b) : 3∣a ∧ 3∣b := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mpr h
  have conv : rotated (a:ZMod 27) (b:ZMod 27)=0 := by
    simpa [rotated,realCube,imagCube] using hz
  obtain ⟨ha,hb⟩ := mod_twentyseven _ _ conv
  have m {t : ℤ} (ht : (9:ZMod 27)*t=0) : 3∣t := by
    have hn : (27:ℤ)∣9*t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp (by simpa using ht)
    omega
  exact ⟨m ha,m hb⟩

/-- A unit congruent to ±2 modulo nine cannot be the trace of a rotated cube,
even when the two coordinates of the cube root have arbitrary denominators. -/
theorem rotated_denominators {D e a b : ℤ} (ne : e≠0)
    (hd : (D:ZMod 9)=2 ∨ (D:ZMod 9)=7) :
    rotated a b ≠ D*e^3 := by
  intro eq
  by_cases h : 3∣e
  · obtain ⟨k,rfl⟩ := h
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := extract (a:=a) (b:=b) ⟨D*k^3,by rw [eq]; ring⟩
    apply rotated_denominators (D:=D) (e:=k) (a:=u) (b:=v) (by omega) hd
    unfold rotated realCube imagCube at *
    apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
    linear_combination eq
  · have he : (3:ZMod 9)*e≠0 := by
      intro H
      have h' : (9:ℤ)∣3*e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by simpa using H)
      omega
    apply mod_nine _ _ _ _ hd he
    have hh := congrArg (fun t : ℤ => (t:ZMod 9)) eq
    simpa [rotated,realCube,imagCube] using hh
termination_by e.natAbs
decreasing_by omega

/-- The original integer pair-sum-one coordinates and the cubic norm equation. -/
theorem slice_identity {D n x y z : ℤ} (hs : x+y=1) (hn : 4*n=1-D^2)
    (hf : x^3+y^3+z^3=n) :
    D^2+3*(x-y)^2=4*(-z)^3 := by
  have hy : y=1-x := by omega
  subst y
  linear_combination hn+4*hf

#print axioms ordinary_even
#print axioms other_rotation
#print axioms rotated_denominators
#print axioms slice_identity
end ThreeCubesResearch.Dec26AnalyticEisensteinObstruction
