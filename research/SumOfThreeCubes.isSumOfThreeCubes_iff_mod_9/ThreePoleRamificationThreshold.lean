import ThreePoleMixedSecants

/-! The mixed-secant unit criterion survives any extension at three of
ramification index at most two. In the quotient by the (e+1)-st power
of the maximal ideal, the residue kernel satisfies 3t=t³=0. -/
namespace ThreeCubesResearch.ThreePoleRamificationThreshold
variable {R k : Type*} [CommRing R] [Field k] [CharP k 3]
variable (red : R →+* k) (nil : ∀ t, red t=0 → (3:R)*t=0 ∧ t^3=0)

include nil in
theorem no_lift (n r : R) (same : red n=(red r)^3) (different : n≠r^3) :
    ¬∃ t : R, n=t^3 := by
  rintro ⟨t,ht⟩
  have cube : (red t-red r)^3=0 := by
    have c : (3:k)=0 := CharP.cast_eq_zero _ 3
    rw [ht,map_pow] at same
    linear_combination same+(-(red t)^2*red r+red t*(red r)^2)*c
  have e : red (t-r)=0 := by rw [map_sub]; exact (pow_eq_zero_iff (by decide)).mp cube
  obtain ⟨h3,hc⟩ := nil _ e
  apply different
  linear_combination ht+hc+(r*t)*h3

include nil in
theorem finite_pair (n a b c : R) (noCube : ¬∃ t : R, n=t^3) (on : a^3+b^3+c^3=n) :
    red a+red b≠0 := by
  intro eq
  obtain ⟨h3,hc⟩ := nil (a+b) (by simpa using eq)
  apply noCube
  exact ⟨c,by linear_combination -on+hc-a*b*h3⟩

include nil in
theorem boundary (n a b c d : R) (h3 : (3:R)≠0) (unit : ∀ t, red t≠0 → IsUnit t)
    (on : a^3+b^3+c^3=n*d^3) (pole : red d=0) :
    red a+red b+red c=0 ∧ (red a=0 ∨ red b=0 ∨ red c=0) := by
  obtain ⟨_,d3⟩ := nil _ pole
  have z : a^3+b^3+c^3=0 := by rw [on,d3,mul_zero]
  have zz := congrArg red z
  simp only [map_add,map_pow,map_zero] at zz
  have sk : (red a+red b+red c)^3=0 := by
    rw [add_pow_char,add_pow_char]; exact zz
  have s0 := (pow_eq_zero_iff (by decide)).mp sk
  refine ⟨s0,?_⟩
  by_contra! bad
  obtain ⟨hs,hc⟩ := nil (a+b+c) (by simpa using s0)
  have eq : (3:R)*(a*b*c)=0 := by linear_combination z-hc+(a*b+b*c+c*a)*hs
  have u := ((unit a bad.1).mul (unit b bad.2.1)).mul (unit c bad.2.2)
  exact h3 (u.mul_left_inj.mp (by simpa using eq))

include nil in
theorem polar (n a b c d X Y Z : R) (h3 : (3:R)≠0) (unit : ∀ t, red t≠0 → IsUnit t)
    (noCube : ¬∃ t : R, n=t^3) (on : a^3+b^3+c^3=n*d^3) (pole : red d=0)
    (primitive : red a≠0 ∨ red b≠0 ∨ red c≠0) (affine : X^3+Y^3+Z^3=n) :
    (red a)^2*red X+(red b)^2*red Y+(red c)^2*red Z≠0 := by
  obtain ⟨sum,zeros⟩ := boundary red nil n a b c d h3 unit on pole
  have xy := finite_pair red nil n X Y Z noCube affine
  have yz := finite_pair red nil n Y Z X noCube (by linear_combination affine)
  have zx := finite_pair red nil n Z X Y noCube (by linear_combination affine)
  rcases zeros with h | h | h
  · have s : red c= -red b := by linear_combination sum-h
    have u : red b≠0 := by intro v; simp [h,v,s] at primitive
    rw [h,s]
    convert mul_ne_zero (pow_ne_zero 2 u) yz using 1 <;> ring
  · have s : red a= -red c := by linear_combination sum-h
    have u : red c≠0 := by intro v; simp [h,v,s] at primitive
    rw [h,s]
    convert mul_ne_zero (pow_ne_zero 2 u) zx using 1 <;> ring
  · have s : red b= -red a := by linear_combination sum-h
    have u : red a≠0 := by intro v; simp [h,v,s] at primitive
    rw [h,s]
    convert mul_ne_zero (pow_ne_zero 2 u) xy using 1 <;> ring

#print axioms no_lift
#print axioms finite_pair
#print axioms boundary
#print axioms polar
end ThreeCubesResearch.ThreePoleRamificationThreshold
