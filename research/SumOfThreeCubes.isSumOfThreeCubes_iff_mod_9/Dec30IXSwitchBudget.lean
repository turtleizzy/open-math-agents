import Mathlib

/-! Bounds for the common order of the two axial factors. -/
namespace ThreeCubesResearch.IX.Switch

/-- d,s are degrees of the two runs. The two axis orders of the left
pair are a,c and those of the right pair b,g. In the forward budget h
is the Y-order of the homogenized left pair. -/
structure Contact (d s e a b c g h : ℕ) : Prop where
  left : 1 ≤ d
  right : 1 ≤ s
  degree : 2*e ≤ d+s-1
  term : d ≤ 2*a
  init : 2*b < s
  leftY : 2*c ≤ d
  rightY : s ≤ 2*g+1
  hom : c ≤ h
  forward : c < g → e + 2*h ≤ d+c
  backward : a > b → e + 2*b ≤ s-1+b
  equalY : c = g → s = d+1 → d = 2*c → e + 2*h ≤ d+c
  full : c = 0 → 0 < g → e + 2*b ≤ s-1

theorem Contact.cap {d s e a b c g h : ℕ} (H : Contact d s e a b c g h) :
    e ≤ d ∧ e ≤ s-1 ∧ (e = d → h = 0) ∧ (e = s-1 → b = 0) := by
  rcases H with ⟨hd,hs,hdeg,ha,hb,hc,hg,hh,hf,hr,he,hu⟩
  have h1 : d ≤ e → e = d ∧ h = 0 := by
    intro hde
    have h2 : e + 2*h ≤ d+c := by
      by_cases lt : c < g
      · exact hf lt
      · exact he (by omega) (by omega) (by omega)
    omega
  have h3 : s-1 ≤ e → e = s-1 ∧ b = 0 := by
    intro hse
    by_cases gt : a > b
    · have := hr gt
      omega
    · have := h1 (by omega)
      have h4 := hu (by omega) (by omega)
      omega
  omega

/-- The two upper bounds on the same multiplicity can use different
actual neighboring laws. -/
theorem budgets {d s e r a b c g h : ℕ}
    (ha : a > b → e ≤ r+b) (hb : r+2*b ≤ s-1)
    (hf : c < g → e ≤ d-2*h+c) (hh : 2*h ≤ d) :
    (c < g → e+2*h ≤ d+c) ∧ (a > b → e+2*b ≤ s-1+b) := by
  omega

/-- If a small factor vanishes to at least k at a chosen axis, its
degree is at least twice k. Two distinct factors could not fit here. -/
theorem common_factor {d s a g : ℕ} (hd : 1 ≤ d) (ha : d ≤ 2*a) (hg : s ≤ 2*g+1)
    (h : d < 2*a ∨ s ≤ 2*g) :
    d+s-1 < 2*(a+g) := by omega

/-- A common factor of degree at least four cannot fit at a change
with these strict endpoint bounds. -/
theorem degree_three {d s e q : ℕ} (he : 0 < e) (ha : d ≤ 2*e)
    (hg : s ≤ 2*e+1) (h : d < 2*e ∨ s ≤ 2*e) (hn : q*e ≤ d+s-1) :
    q ≤ 3 := by
  by_contra! hh
  have h1 := Nat.mul_le_mul_right e (show 4 ≤ q by omega)
  omega

#print axioms Contact.cap
#print axioms budgets
#print axioms common_factor
#print axioms degree_three

end ThreeCubesResearch.IX.Switch
