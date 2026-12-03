import Mathlib

/-! Finite algebra in the exact Richmond denominator calculation. -/
namespace ThreeCubesResearch.PositiveRichmondDenominators

variable {R : Type*} [CommRing R]

def norm (a b : R) := a^2-a*b+b^2
def X (a b : R) := (a+b)*norm a b
def Y (a b : R) := 3*b*a^2-a^3-b^3
def Z (a b : R) := 3*a*b*(a-b)

theorem homogeneous (G a b : R) :
    X (G*a) (G*b)=G^3*X a b ∧ Y (G*a) (G*b)=G^3*Y a b ∧
    Z (G*a) (G*b)=G^3*Z a b ∧ norm (G*a) (G*b)=G^2*norm a b := by
  dsimp [X,Y,Z,norm]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem source (s t n : R) :
    let k := 3*n*t^3
    X (s^3) k ^ 3 + Y (s^3) k ^ 3 + Z (s^3) k ^ 3 =
      n*(3*t*s^2*norm (s^3) k)^3 := by
  dsimp [X,Y,Z,norm]
  ring

theorem primitive {K : Type*} [Field K] (h₃ : (3:K)≠0) {a b : K}
    (hab : a≠0 ∨ b≠0) : X a b≠0 ∨ Y a b≠0 ∨ Z a b≠0 := by
  by_cases ha : a=0
  · subst a
    left
    simpa [X,norm,pow_succ] using pow_ne_zero 3 (hab.resolve_left (by simp))
  by_cases hb : b=0
  · subst b
    left
    simpa [X,norm,pow_succ] using pow_ne_zero 3 ha
  by_cases e : a=b
  · subst b
    right; left
    convert pow_ne_zero 3 ha using 1
    dsimp [Y]; ring
  exact Or.inr (Or.inr (mul_ne_zero (mul_ne_zero (mul_ne_zero h₃ ha) hb) (sub_ne_zero.mpr e)))

theorem three_unit (a b : ZMod 3) : X a b=a+b := by
  revert a b
  decide

theorem opposite_units_nine (a b : ZMod 9)
    (ha : a.val % 3 ≠ 0) (hab : (a+b).val % 3=0) : Y a b≠0 := by
  revert hab ha a b
  decide

theorem norm_root {K : Type*} [Field K] {a b : K} (H : norm a b=0) :
    a^3= -b^3 ∧ Y a b=3*b*a^2 := by
  dsimp [norm] at H
  constructor
  · linear_combination (a+b)*H
  · unfold Y
    linear_combination -(a+b)*H

theorem positive_chamber (a b : ℝ) (hb : 0<b) (h₁ : 5*b≤4*a) (h₂ : 4*a≤7*b) :
    0<X a b ∧ 0<Y a b ∧ 0<Z a b ∧ 0<norm a b := by
  have ha : 0<a := by linarith
  have gap : 0<a-b := by linarith
  have upper : 0<2*b-a := by linarith
  have hn : 0<norm a b := by
    unfold norm
    nlinarith [mul_pos ha gap, sq_pos_of_pos hb]
  have diff : 0<a^2-b^2 := by nlinarith [mul_pos gap (show 0<a+b by linarith)]
  refine ⟨mul_pos (by linarith) hn,?_,?_,hn⟩
  · unfold Y
    nlinarith [mul_pos (sq_pos_of_pos ha) upper,mul_pos hb diff]
  · unfold Z
    positivity

#print axioms homogeneous
#print axioms source
#print axioms primitive
#print axioms three_unit
#print axioms opposite_units_nine
#print axioms norm_root
#print axioms positive_chamber
end ThreeCubesResearch.PositiveRichmondDenominators
