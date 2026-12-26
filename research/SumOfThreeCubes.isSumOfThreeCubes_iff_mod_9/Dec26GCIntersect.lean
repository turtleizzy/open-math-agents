import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Finite algebraic-integer menus for the signed three-cubes problem.
The character argument is stated over an arbitrary commutative ring with
an additive cubic character on the nonzero products used. -/

namespace ThreeCubesResearch.Dec26GCIntersect

variable {R : Type*} [CommRing R]

def f (s c x : R) := x^2-s*x+c

def Q (s c x : R) := (-3*s)*f s c x

theorem residual {s c n : R} (e : 3*s*c=s^3-n) (x : R) :
    Q s c x = n-x^3-(s-x)^3 := by
  unfold Q f
  linear_combination -e

theorem product {x k t s c : R} (e : f s c x=k*t) :
    Q s c x * Q s c (x-k)=((-3*s)*k^2)*Q s c (x-t) := by
  unfold Q
  unfold f at *
  linear_combination (3*s)^2*(x^2-s*x+c + k*t - k*(2*x-s))*e

theorem color : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a=b := by
  decide

/-- The allowed increments are k times cubes of units. A finite sum
of them giving the displacement f(x)/k forces a zero character. -/
theorem collision [IsDomain R] {s c k x : R} {L : List R} {χ : R → ZMod 3}
    (hprod : ∀ a b : R, a*b ≠ 0 → χ (a*b)=χ a+χ b)
    (hn : ∀ y, Q s c y ≠ 0)
    (hstep : ∀ u : R, u=k ∨ u ∈ L → IsUnit u ∧ χ ((-3*s)*u^2)=0)
    (hx : f s c x=k*L.sum) : ∃ y : R, χ (Q s c y)=0 := by
  by_contra! h
  have move (y u t : R) (hu : u=k ∨ u ∈ L) (ht : f s c y=u*t) :
      χ (Q s c y)+χ (Q s c (y-u))=χ (Q s c (y-t)) := by
    have he := product ht
    have hne : Q s c y * Q s c (y-u) ≠ 0 := mul_ne_zero (hn _) (hn _)
    have hnr := hne
    rw [he] at hnr
    rw [← hprod _ _ hne, he, hprod _ _ hnr, (hstep u hu).2, zero_add]
  have stay (y u : R) (hu : u=k ∨ u ∈ L) : χ (Q s c (y-u))=χ (Q s c y) := by
    obtain ⟨t,ht⟩ := (isUnit_iff_dvd_one.mp (hstep u hu).1).trans (one_dvd (f s c y))
    apply Eq.symm
    apply color _ _ (h y) (h (y-u))
    rw [move y u t hu ht]
    exact h _
  have travel (B : List R) (hb : ∀ u ∈ B, u ∈ L) :
      χ (Q s c (x-B.sum))=χ (Q s c x) := by
    induction B with
    | nil => simp
    | cons u B ih =>
      rw [List.sum_cons, add_comm, ← sub_sub, stay _ u (.inr (hb u (by simp)))]
      exact ih (fun v hv => hb v (by simp [hv]))
  have hloop := move x k L.sum (.inl rfl) hx
  rw [travel L (fun _ ha => ha)] at hloop
  exact h (x-k) (add_left_cancel (hloop.trans (add_zero _).symm))

theorem seed2 (t h : R) (e : t^3=2) :
    (t + 1)*(t^2 - t + 1)=3 ∧
    3*(t + 1)*(-h*(t^2 - t + 1) + t)=(t + 1)^3-(3+9*h) := by
  constructor
  · linear_combination (1)*e
  · linear_combination (-3*h - 1)*e

theorem seed3 (t h : R) (e : t^3=3) :
    (t)*(t^2)=3 ∧
    3*(t)*(-h*t^2)=(t)^3-(3+9*h) := by
  constructor
  · linear_combination (1)*e
  · linear_combination (-3*h - 1)*e

theorem seed6 (t h : R) (e : t^3=6) :
    (t^2 + 2*t + 3)*(t^2 - 3)=3 ∧
    3*(t^2 + 2*t + 3)*(-h*(t^2 - 3) + 3*t^2 + 6*t + 12)=(t^2 + 2*t + 3)^3-(3+9*h) := by
  constructor
  · linear_combination (t + 2)*e
  · linear_combination (-3*h*t - 6*h - t^3 - 6*t^2 - 12*t - 14)*e

theorem seed12 (t h : R) (e : t^3=12) :
    (-t^2 + t + 3)*(4*t^2 + 9*t + 21)=3 ∧
    3*(-t^2 + t + 3)*(-h*(4*t^2 + 9*t + 21) - 3*t^2 + 3*t - 12)=(-t^2 + t + 3)^3-(3+9*h) := by
  constructor
  · linear_combination (-4*t - 5)*e
  · linear_combination (12*h*t + 15*h + t^3 - 3*t^2 + 3*t + 11)*e

end ThreeCubesResearch.Dec26GCIntersect

#print axioms ThreeCubesResearch.Dec26GCIntersect.residual
#print axioms ThreeCubesResearch.Dec26GCIntersect.product
#print axioms ThreeCubesResearch.Dec26GCIntersect.color
#print axioms ThreeCubesResearch.Dec26GCIntersect.collision
#print axioms ThreeCubesResearch.Dec26GCIntersect.seed2
#print axioms ThreeCubesResearch.Dec26GCIntersect.seed3
#print axioms ThreeCubesResearch.Dec26GCIntersect.seed6
#print axioms ThreeCubesResearch.Dec26GCIntersect.seed12
