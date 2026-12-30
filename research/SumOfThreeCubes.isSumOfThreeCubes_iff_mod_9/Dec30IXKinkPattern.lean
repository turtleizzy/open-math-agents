import Mathlib

/-! Finite order alternatives for degrees three and four and the forced neighboring degrees. -/
namespace ThreeCubesResearch.IX.Kink

/-- If the only active initial numerator term is Y³ the incoming
factor must occupy the whole sextic, enabling power transfer. -/
theorem sextic {a e : ℕ} (ha : a ≤ 4) (hi : 3 ≤ e)
    (hs : 2*e ≤ a+2) : a = 4 ∧ e = 3 := by omega

/-- The incoming pure sextic has already been excluded. The last
implication is the consequence of reverse transport through a unit
backward denominator. -/
theorem cubic_orders {k u l e d : ℕ}
    (hk : 2 ≤ k) (hkd : k ≤ 3) (hkn : k ≠ 3) (hu : 2 ≤ u)
    (hnext : d ≤ 4) (hs : 2*e ≤ 2+d) (hprod : e = u+l)
    (hback : l = 0 → k = 3) : k = 2 ∧ u = 2 ∧ l = 1 ∧ e = 3 := by omega

/-- For degree four the first comparison uses the vanishing of the
initial denominator and the second uses the endpoint order test. -/
theorem quartic_orders {k u l e r a d : ℕ}
    (hk : 3 ≤ k) (hu : 2 ≤ u) (ha : a ≤ 4) (hd : d ≤ 4)
    (hi : 2*e ≤ a+3) (ho : 2*r ≤ 3+d) (hp : e = k+l)
    (hend : 3 ≤ u → u ≤ r ∧ (u = r → k = 4)) :
    k = 3 ∧ e = 3 ∧ l = 0 ∧ u = 2 := by omega

/-- A positive-b run has a zero-b run on each side. The incoming
order is at least d-1 and the outgoing order in Y is at least the
degree on the right. -/
def Between (a d c : ℕ) : Prop :=
  a ≤ 2 ∧ 2 ≤ d ∧ ∃ e f : ℕ,
    d-1 ≤ e ∧ 2*e ≤ a+d-1 ∧ c ≤ f ∧ 2*f ≤ d+c-1

theorem Between.left {a d c : ℕ} (h : Between a d c) :
    d ≤ a+1 ∧ d ≤ 3 := by
  obtain ⟨ha,hd,e,f,hi,he,-,-⟩ := h
  omega

theorem Between.before_two {a d : ℕ} (h : Between a d 2) :
    a = 2 ∧ d = 3 := by
  obtain ⟨h1,h2⟩ := h.left
  obtain ⟨ha,hd,e,f,-,-,ho,hf⟩ := h
  omega

theorem force_pattern {a d b e : ℕ} (h1 : Between a d b) (h2 : Between b e 2) :
    a = 2 ∧ d = 3 ∧ b = 2 ∧ e = 3 := by
  obtain ⟨hb,he⟩ := h2.before_two
  subst b
  exact ⟨h1.before_two.1,h1.before_two.2,rfl,he⟩

#print axioms sextic
#print axioms cubic_orders
#print axioms quartic_orders
#print axioms Between.left
#print axioms Between.before_two
#print axioms force_pattern

end ThreeCubesResearch.IX.Kink
