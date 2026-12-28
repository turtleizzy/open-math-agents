import Dec27CRHessianIdentity
import Dec27HermitianFree

/-! Integral recovery from two coordinates of a rational row.
    Bézout can reduce this to one coordinate. -/
namespace ThreeCubesResearch.CRHessian

theorem gap {n a y : ℤ} (h t u w : ℚ) (hw : W n h t u=w^2)
    (hg : G h (C n h t u) (j n h t u)≠0)
    (ha : G h (C n h t u) (j n h t u)*a=3*n*w^2)
    (hy : G h (C n h t u) (j n h t u)*y=n*V n h t u)
    (an : a ≠ 0) :
    ∃ r : ℚ, 3*(a:ℚ)*r^2 = 4*((n:ℚ)-y^3)-a^3 := by
  let g := G h (C n h t u) (j n h t u)
  let z := Z h (C n h t u) (j n h t u) (L n t u)
  have a0 : (a:ℚ) ≠ 0 := by exact_mod_cast an
  have nw : w ≠ 0 := by
    intro e
    rw [e] at ha
    exact mul_ne_zero hg a0 (ha.trans (by ring))
  let r := z / (6*w*g)
  have eq : 6*w*g*r=z := mul_div_cancel₀ _ (mul_ne_zero (by positivity) hg)
  have e : 6*w*g*(2*((r+a)/2)-a)=z := by linear_combination eq
  have hr := relation n h t u
  rw [hw] at hr
  have f := extract hg hr ha hy e
  exact ⟨r,by linear_combination 4*f⟩

theorem two {n a y c : ℤ} (h t u w : ℚ) (hw : W n h t u=w^2)
    (hg : G h (C n h t u) (j n h t u)≠0)
    (ha : G h (C n h t u) (j n h t u)*a=3*n*w^2)
    (hy : G h (C n h t u) (j n h t u)*y=n*V n h t u)
    (an : a ≠ 0) (sf : Squarefree (3*c)) (dv : a ∣ c*(n-y^3)) :
    ∃ x : ℤ, x^3+y^3+(a-x)^3=n := by
  obtain ⟨r,er⟩ := gap h t u w hw hg ha hy an
  have hq : 3*((a:ℚ)^2*r.num)^2=
      (r.den:ℚ)^2*a^3*(4*(n-y^3)-a^3) := by
    rw [←Rat.mul_den_eq_num]
    linear_combination a^3*(r.den:ℚ)^2*er
  have hi : 3*(a^2*r.num)^2=(r.den:ℤ)^2*a^3*(4*(n-y^3)-a^3) := by
    exact_mod_cast hq
  have hd : (r.den:ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  obtain ⟨x,hx⟩ := NormGrid.Hermitian.relax hd an sf dv hi
  have he : r.num=(r.den:ℤ)*(2*x-a) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 an)
    linear_combination hx
  rw [he] at hi
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ (show 4*(r.den:ℤ)^2*a^3 ≠ 0 by positivity)
  linear_combination hi

theorem integral_second {g c k A₀ U₀ p q n a : ℤ} {w : ℚ}
    (hw : (A₀:ℚ)*c-U₀*(1+k) = w^2)
    (hg : g = c*(3*q)+(1+k)*(3*p))
    (ha : (g:ℚ)*a = 3*n*w^2)
    (hc : IsCoprime c (1+k)) :
    ∃ y : ℤ, g*y=n*(A₀*(3*p)+U₀*(3*q)) := by
  rw [←hw] at ha
  have e : g*a=3*n*(A₀*c-U₀*(1+k)) := by exact_mod_cast ha
  obtain ⟨i,l,eq⟩ := hc
  refine ⟨i*(n*U₀+p*a)+l*(n*A₀-q*a),?_⟩
  linear_combination (i*p-l*q)*e + n*(i*U₀+l*A₀)*hg +
    n*(A₀*(3*p)+U₀*(3*q))*eq

#print axioms gap
#print axioms two
#print axioms integral_second

end ThreeCubesResearch.CRHessian
