import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Recovering integral points on a line from its other intersections with
the affine cubic. The leading coefficient controls the common denominator
of the third point, even when the first two intersections are nonintegral. -/

namespace ThreeCubesResearch.IntegralSecant

open SumOfThreeCubes

private theorem peel_quad {a b c x d : ℤ} (hd : d≠0) (hx : IsCoprime d x)
    (h : a*x^2+b*x*d+c*d^2=0) :
    ∃ l k : ℤ, a=d*l ∧ b=d*k-x*l ∧ c= -x*k := by
  have hda : d ∣ a := hx.pow_right.dvd_of_dvd_mul_right
    (show d ∣ a*x^2 from ⟨-b*x-c*d,by linear_combination h⟩)
  obtain ⟨l,hl⟩ := hda
  rw [hl] at h
  have he : (b+x*l)*x+c*d=0 := by
    apply mul_left_cancel₀ hd
    linear_combination h
  have hdb : d ∣ b+x*l := hx.dvd_of_dvd_mul_right ⟨-c,by linear_combination he⟩
  obtain ⟨k,hk⟩ := hdb
  refine ⟨l,k,hl,by linear_combination hk,?_⟩
  rw [hk] at he
  apply mul_left_cancel₀ hd
  linear_combination he

/-- Integral coefficients of the quotient by a primitive linear factor. -/
theorem peel_cubic {a b c h x d : ℤ} (hd : d≠0) (hx : IsCoprime d x)
    (hr : a*x^3+b*x^2*d+c*x*d^2+h*d^3=0) :
    ∃ A B C : ℤ, a=d*A ∧ b=d*B-x*A ∧ c=d*C-x*B ∧ h= -x*C := by
  have hda : d ∣ a := hx.pow_right.dvd_of_dvd_mul_right
    (show d ∣ a*x^3 from ⟨-b*x^2-c*x*d-h*d^2,by linear_combination hr⟩)
  obtain ⟨A,hA⟩ := hda
  rw [hA] at hr
  have he : (b+x*A)*x^2+c*x*d+h*d^2=0 := by
    apply mul_left_cancel₀ hd
    linear_combination hr
  obtain ⟨B,C,hB,hC,hD⟩ := peel_quad hd hx he
  exact ⟨A,B,C,hA,by linear_combination hB,hC,hD⟩

/-- A binary cubic with two distinct reduced rational roots factors over the
integers. The leftover linear factor has leading coefficient a/(d*e). -/
theorem two_roots {a b c f x d y e : ℤ} (hd : d≠0) (he : e≠0)
    (hx : IsCoprime d x) (hy : IsCoprime e y) (hne : d*y-x*e ≠ 0)
    (h1 : a*x^3+b*x^2*d+c*x*d^2+f*d^3=0)
    (h2 : a*y^3+b*y^2*e+c*y*e^2+f*e^3=0) :
    ∃ l k : ℤ, a=d*e*l ∧ ∀ t s : ℤ,
      a*t^3+b*t^2*s+c*t*s^2+f*s^3=(d*t-x*s)*(e*t-y*s)*(l*t+k*s) := by
  obtain ⟨A,B,C,ha,hb,hc,hf⟩ := peel_cubic hd hx h1
  have herr : (d*y-x*e)*(A*y^2+B*y*e+C*e^2)=0 := by
    rw [ha,hb,hc,hf] at h2; linear_combination h2
  obtain ⟨l,k,hA,hB,hC⟩ := peel_quad he hy ((mul_eq_zero.mp herr).resolve_left hne)
  refine ⟨l,k,by rw [ha,hA]; ring,?_⟩
  intro t s
  rw [ha,hb,hc,hf,hA,hB,hC]
  ring

abbrev Vector := Fin 3 → ℤ

def total (v : Vector) : ℤ := v 0^3 + v 1^3 + v 2^3

def onLine (u v : Vector) (t d : ℤ) : Vector := fun i => d*u i+t*v i

private def squareTerm (u v : Vector) : ℤ := 3*(u 0*v 0^2+u 1*v 1^2+u 2*v 2^2)

private theorem expand (u v : Vector) (n t d : ℤ) :
    total (onLine u v t d)-n*d^3 = total v*t^3+squareTerm u v*t^2*d+
      squareTerm v u*t*d^2+(total u-n)*d^3 := by
  dsimp [total,onLine,squareTerm]; ring

/-- A small nonzero leading coefficient forces an integral intersection on
the same line. The two given intersection parameters have denominators d,e. -/
theorem integral_of_small_leading (n : ℤ) (u v : Vector) {x d y e : ℤ}
    (hd : 0 < d) (he : 0 < e) (hx : IsCoprime d x) (hy : IsCoprime e y)
    (hne : d*y-x*e ≠ 0) (h1 : total (onLine u v x d)=n*d^3)
    (h2 : total (onLine u v y e)=n*e^3) (hlead : total v ≠ 0)
    (hsmall : |total v| < 2*(d*e)) : IsSumOfThreeCubes n := by
  have hroot {t s : ℤ} (h : total (onLine u v t s)=n*s^3) :
      total v*t^3+squareTerm u v*t^2*s+squareTerm v u*t*s^2+(total u-n)*s^3=0 := by
    rw [← expand,h,sub_self]
  obtain ⟨l,k,hl,hf⟩ := two_roots hd.ne' he.ne' hx hy hne (hroot h1) (hroot h2)
  have hpos := mul_pos hd he
  rw [hl,abs_mul,abs_of_pos hpos,mul_comm 2] at hsmall
  have hlt := lt_of_mul_lt_mul_left hsmall (le_of_lt hpos)
  have hu : l=1 ∨ l= -1 := by
    have hz : l≠0 := by rintro rfl; simp [hl] at hlead
    have := abs_lt.mp hlt
    omega
  have hr : l*(-l*k)+k*1=0 := by rcases hu with h|h <;> rw [h] <;> ring
  have hf' := hf (-l*k) 1
  rw [hr,mul_zero,← expand] at hf'
  let p := onLine u v (-l*k) 1
  exact ⟨p 0,p 1,p 2,by change n=total (onLine u v (-l*k) 1); linarith⟩

end ThreeCubesResearch.IntegralSecant
