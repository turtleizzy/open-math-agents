import Mathlib

/-! A crossing of the two transported determinants along a run. -/
namespace ThreeCubesResearch.IX.Tent

/-- The rank-two identity can use different transport scalars
on the two copies of the middle pair. -/
theorem minors {K : Type*} [CommRing K]
    (a b c d e f : K) :
    ((a*f-b*e)*c = (a*d-b*c)*e + (c*f-d*e)*a) ∧
    ((a*f-b*e)*d = (a*d-b*c)*f + (c*f-d*e)*b) := by
  constructor <;> ring

/-- The two constant branches of the axial orders are irrelevant.
A strict comparison gives the value of the sum of the two orders. -/
theorem envelope {t s P Q L l H J H₁ J₁ K M z : ℝ}
    (ht : 0 < t) (hs : 0 < s)
    (hp : P < L) (hq : Q < l) (hh : 0 ≤ H) (hj : 0 ≤ J)
    (hh' : H ≤ H₁) (hj' : J ≤ J₁)
    (hk : l*(t+s)+H₁ ≤ K) (hm : L*(t+s)+J₁ ≤ M)
    (hdet : ∀ u v : ℝ,
      u = min (P*t+J) (K-l*t+J) →
      v = min (Q*s+H) (M-L*s+H) →
      u ≠ v → z = min u v)
    (hn : P*t+J ≠ Q*s+H) :
    z = min (P*t+J) (Q*s+H) := by
  have h₁ : P*t+J < M-L*s+H := by
    linarith [mul_lt_mul_of_pos_right hp ht]
  have h₂ : Q*s+H < K-l*t+J := by
    linarith [mul_lt_mul_of_pos_right hq hs]
  have h := hdet _ _ rfl rfl
  rcases hn.lt_or_gt with hlt | hgt
  · have h₃ := lt_min hlt h₁
    rw [min_eq_left (hlt.trans h₂).le] at h
    rw [h h₃.ne, min_eq_left h₃.le, min_eq_left hlt.le]
  · have h₃ := lt_min hgt h₂
    rw [min_eq_left (hgt.trans h₁).le] at h
    rw [h h₃.ne', min_eq_right h₃.le, min_eq_right hgt.le]

/-- The sign changes at most once under the two endpoint support
bounds on the projection slopes. -/
theorem strict_crossing {t t' s s' P Q H H' J J' : ℝ}
    (h₁ : H'-H < P*(t'-t)) (h₂ : J-J' < Q*(s-s')) :
    (P*t+J)-(Q*s+H) < (P*t'+J')-(Q*s'+H') := by
  linarith

/-- The deficit of a concave function from its chord is nonnegative.
If it and a second concave function sum to J plus an affine term,
its deficit is bounded by the deficit of J. -/
theorem chord {a b x g₁ g₂ gx f₁ f₂ fx j₁ j₂ jx P Q : ℝ}
    (h₁ : f₁ + g₁ = P*a+Q+j₁) (h₂ : f₂ + g₂ = P*b+Q+j₂)
    (h₃ : fx + gx = P*x+Q+jx)
    (hf : (x-a)*(f₂-f₁) ≤ (b-a)*(fx-f₁))
    (hg : (x-a)*(g₂-g₁) ≤ (b-a)*(gx-g₁)) :
    0 ≤ (b-a)*(gx-g₁) - (x-a)*(g₂-g₁) ∧
    (b-a)*(gx-g₁) - (x-a)*(g₂-g₁) ≤
      (b-a)*(jx-j₁) - (x-a)*(j₂-j₁) := by
  refine ⟨by linarith, ?_⟩
  have h : (b-a)*((fx+gx)-(f₁+g₁)) - (x-a)*((f₂+g₂)-(f₁+g₁)) =
      (b-a)*(jx-j₁) - (x-a)*(j₂-j₁) := by
    rw [h₁,h₂,h₃]
    ring
  linarith

/-- Apply the preceding comparison to a point near the initial
endpoint where both slopes are still constant. -/
theorem tangent {x t P F fx y A J j K : ℝ}
    (hx : 0 < x)
    (h₁ : fx + A*x = P*x + (J-j*x))
    (h₂ : F + y = P*t + K)
    (hf : x*(F-J) ≤ t*(fx-J)) :
    A*t + K - J + j*t ≤ y := by
  apply le_of_mul_le_mul_left _ hx
  have h : x*(F-J) - t*(fx-J) = x*(A*t+K-J+j*t)-x*y := by
    linear_combination x*h₂ - t*h₁
  linarith

/-- With constant projected orders the two endpoint slopes determine
the entire margin and obey a rational equality. -/
theorem apex_ratio {t s P Q A B y : ℝ}
    (ht : 0 < t) (heq : P*t=Q*s)
    (h₁ : A*t ≤ y) (h₂ : y ≤ A*t)
    (h₃ : B*s ≤ y) (h₄ : y ≤ B*s) :
    A*Q=B*P := by
  have h : A*t=B*s := by linarith
  apply mul_right_cancel₀ ht.ne'
  linear_combination Q*h - B*heq

#print axioms minors
#print axioms envelope
#print axioms strict_crossing
#print axioms chord
#print axioms tangent
#print axioms apex_ratio

end ThreeCubesResearch.IX.Tent
