import Dec27IDTraceWindow

/-! No cancellation of the linear congruence when the input denominator
    is large. -/
namespace ThreeCubesResearch.IDTraceNorm

variable {x y a b h c t : ℤ}

theorem cofactor {h c T W M r p L : ℤ}
    (hh : 4≤h) (hc : 0<c) (ht : 0<T) (m : 0<M) (hr : 0<r)
    (l : 2*T ≤ c*W) (u : c*W ≤ 4*T) (q : 3*c*p ≤ 8*h*T*r)
    (e : |L| * r ≤ 2*M*W*r + 6*M*p) :
    |L| < h^3*M^2*W ∧ c*|L| ≤ 4*h^3*M^2*T := by
  have hp : 0<h := by omega
  have v : 0<W := pos_of_mul_pos_right (by linarith : 0<c*W) hc.le
  have i : c*|L| ≤ 2*M*(c*W) + 16*h*M*T := by
    apply le_of_mul_le_mul_right _ hr
    linear_combination c*e+2*M*q
  have b : 2*M+8*h*M < h^3*M^2 := by
    have t₁ : h^3 ≥ 16*h := by
      have p₁ : 16 ≤ h^2 := by nlinarith
      linear_combination h*p₁
    have t₂ : h^3 > 2+8*h := by linarith
    have t₃ : M≤M^2 := by nlinarith
    linear_combination M*t₂+h^3*t₃
  have z : |L| ≤ (2*M+8*h*M)*W := by
    apply le_of_mul_le_mul_left _ hc
    linear_combination i+8*h*M*l
  have s := z.trans_lt (mul_lt_mul_of_pos_right b v)
  refine ⟨s,?_⟩
  linear_combination c*s.le+h^3*M^2*u

theorem modulus (e : aligned h c t a b x y) (p : IsCoprime x y)
    (hh : 4≤h) (hc : 0<c) (ht : 0 < |t|) (hm : 0 < m a b) (hr : 0<q x y)
    (l : 2*|t| ≤ c*|A a b x y|) (u : c*|A a b x y| ≤ 4*|t|)
    (q₁ : 3*c*|x*y*(x+y)| ≤ 8*h*|t| * q x y) :
    c*q x y ≤ 8*(Int.gcd (q x y) c : ℤ)*h^3*(m a b)^2*|t| := by
  have hp : 0<h := by omega
  obtain ⟨s,w⟩ := cofactor hh hc ht hm hr l u q₁ (bound_L a b x y)
  let U := h^3*(m a b)^2*A a b x y
  let E := U - L a b x y
  let D : ℤ := Int.gcd (q x y) c
  have di : 0<D := by
    dsimp [D]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left c hr.ne'
  have hu : |U|=h^3*(m a b)^2*|A a b x y| :=
    abs_mul _ _ |>.trans (by rw [abs_of_pos (by positivity : 0<h^3*(m a b)^2)])
  have he : E ≠ 0 := by
    intro g
    have a' : U=L a b x y := sub_eq_zero.mp g
    rw [←hu,a'] at s
    exact lt_irrefl _ s
  have dvd : q x y∣E*D := by
    apply dvd_mul_gcd_of_dvd_mul
    rw [mul_comm]
    exact e.linear_dvd p
  have d₁ : q x y ≤ |E| * D := by
    have hv : q x y ∣ |E*D| := by
      rcases le_total 0 (E*D) with l|l
      · rwa [abs_of_nonneg l]
      · rwa [abs_of_nonpos l,dvd_neg]
    have i := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero he di.ne')) hv
    rw [abs_mul,abs_of_pos di] at i
    exact i
  have z : c*|E| ≤ 8*h^3*(m a b)^2*|t| := by
    have i := abs_add_le U (-(L a b x y))
    rw [←sub_eq_add_neg,hu,abs_neg] at i
    unfold E
    linear_combination c*i+w+h^3*(m a b)^2*u
  change c*q x y ≤ 8*D*h^3*(m a b)^2*|t|
  linear_combination c*d₁+D*z

#print axioms modulus
end ThreeCubesResearch.IDTraceNorm
