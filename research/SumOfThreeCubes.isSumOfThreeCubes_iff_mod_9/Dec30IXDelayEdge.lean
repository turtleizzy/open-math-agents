import Dec30IXHingePath

/-! Boundary multiplicity and split formulas. -/
namespace ThreeCubesResearch.IX.Delay

/-- The boundary outgoing order e=a still gives the degree floor six.
Here p is the right denominator order if the two lowest orders cancel. -/
theorem floor {a e k u p : ℤ}
    (ha : 1 ≤ a) (hk : 2*a+1 < 4*k) (hu : a ≤ 2*u)
    (hk' : 3*k ≤ 2*a) (hu' : 3*u+1 ≤ e+a) (he : e ≤ a)
    (hp : e=a → 2*u-a+1 ≤ p ∧ u+p ≤ a-1) :
    6 ≤ a ∧ 3*u+1 ≤ 2*a-1 := by omega

/-- Neither b=2e nor b=2e+1 has enough room for the Y-index e. -/
theorem vertical {b e w : ℤ} (hb : b ≤ 2*e+1) (hw : b ≤ 2*w) :
    b-1-w < e := by omega

/-- For the more restrictive setting of Hinge only, the old score
also increases in the boundary case e=a giving b=2a+1. -/
theorem hinge_extra {a d b : ℤ} (hd : d ≤ 2*a-2) (h₀ : 0 ≤ d) (hb : b = 2*a+1)
    (L : Bool) :
    ThreeCubesResearch.IX.Hinge.potential d L <
      ThreeCubesResearch.IX.Hinge.potential b false := by
  cases L <;> simp [ThreeCubesResearch.IX.Hinge.potential]
  all_goals try split_ifs
  all_goals omega

/-- The two arguments of the minimum in Tent agree at the split.
The margin is continuous there. -/
theorem slope {d k u f g T S : ℝ}
    (ht : T ≠ 0)
    (h₁ : (g-d/2-1/4)*T=(f-d/2+1/4)*S)
    (h₂ : (k-d/2-1/4)*T=(u-d/2+1/4)*S) :
    (4*k-2*d-1)*(4*f-2*d+1)=(4*u-2*d+1)*(4*g-2*d-1) := by
  apply mul_right_cancel₀ ht
  linear_combination 4*(4*f-2*d+1)*h₂ - 4*(4*u-2*d+1)*h₁

#print axioms floor
#print axioms vertical
#print axioms hinge_extra
#print axioms slope

end ThreeCubesResearch.IX.Delay
