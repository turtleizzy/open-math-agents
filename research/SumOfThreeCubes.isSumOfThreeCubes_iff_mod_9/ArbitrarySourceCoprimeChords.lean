import CubicPath

/-! Polar and boundary interpolation for prime companions of any fixed source. -/
namespace ThreeCubesResearch.ArbitrarySourceCoprimeChords
open CubicPath

theorem clear_old {K : Type*} [Field K] (n : K) (A B : Point K)
    (old : A 3 = 0) (unit : B 3 ≠ 0) (polar : mix n A B ≠ 0) :
    chord n A B 3 ≠ 0 := by
  simp [chord, old, unit, polar]

theorem clear_new {K : Type*} [Field K] (n : K) (A B : Point K)
    (old : A 3 ≠ 0) (prime : B 3 = 0) (polar : mix n B A ≠ 0) :
    chord n A B 3 ≠ 0 := by
  simp [chord, prime, old, polar]

theorem quadratic_three {K : Type*} [Field K] (a b c s t u : K)
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u)
    (hs : a + b*s + c*s^2 = 0) (ht : a + b*t + c*t^2 = 0)
    (hu : a + b*u + c*u^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hst : b + c*(s+t) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr st)
    linear_combination hs - ht
  have hsu : b + c*(s+u) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr su)
    linear_combination hs - hu
  have hc : c = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr tu)
    linear_combination hst - hsu
  simp [hc] at hst
  simp [hc, hst] at hs
  exact ⟨hs, hst, hc⟩

/-- On the line a*x + b*y + c*z = 0, the three square coordinates are
independent even after evaluation at three distinct finite directions. -/
theorem boundary_polar {K : Type*} [Field K] [CharZero K]
    (a b c X Y Z s t u : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u)
    (hs : X*c^2 + Y*c^2*s^2 + Z*(a+b*s)^2 = 0)
    (ht : X*c^2 + Y*c^2*t^2 + Z*(a+b*t)^2 = 0)
    (hu : X*c^2 + Y*c^2*u^2 + Z*(a+b*u)^2 = 0) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  obtain ⟨h0, h1, h2⟩ := quadratic_three (X*c^2+Z*a^2) (2*a*b*Z)
    (Y*c^2+Z*b^2) s t u st su tu (by linear_combination hs)
    (by linear_combination ht) (by linear_combination hu)
  have hz : Z = 0 := (mul_eq_zero.mp h1).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
  simp [hz, hc] at h0 h2
  exact ⟨h0, h2, hz⟩

def boundaryPoint {K : Type*} [Field K] (a b c t : K) : Point K :=
  ![c,c*t,-(a+b*t),0]

/-- The residual-denominator sextic of an affine source cannot vanish at
all three distinct boundary points of the prime chart. -/
theorem residual_at_boundary {K : Type*} [Field K] [CharZero K]
    (n a b c s t u : K) (A : Point K) (hn : n ≠ 0) (onA : On n A) (hd : A 3 ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) :
    ¬ (chord n A (boundaryPoint a b c s) 3 = 0 ∧
      chord n A (boundaryPoint a b c t) 3 = 0 ∧
      chord n A (boundaryPoint a b c u) 3 = 0) := by
  rintro ⟨h1,h2,h3⟩
  have kill (r : K) (h : chord n A (boundaryPoint a b c r) 3 = 0) :
      A 0*c^2+A 1*c^2*r^2+A 2*(a+b*r)^2=0 := by
    have hr : mix n (boundaryPoint a b c r) A = 0 := by
      change mix n (boundaryPoint a b c r) A*A 3-
        mix n A (boundaryPoint a b c r)*0=0 at h
      simpa [hd] using h
    dsimp [mix,boundaryPoint] at hr
    linear_combination hr
  obtain ⟨hx,hy,hz⟩ := boundary_polar a b c (A 0) (A 1) (A 2) s t u
    ha hb hc st su tu (kill s h1) (kill t h2) (kill u h3)
  simp [On,hx,hy,hz,hn,hd] at onA

#print axioms clear_old
#print axioms clear_new
#print axioms quadratic_three
#print axioms boundary_polar
#print axioms residual_at_boundary
end ThreeCubesResearch.ArbitrarySourceCoprimeChords
