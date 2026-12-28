import Dec27IDReciprocalIndex
import Dec27CurveScale
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A strict bound on a quadratic form forces exact integrality
even on rationally rescaled pairs of divisors. -/
namespace ThreeCubesResearch.ID.Reciprocal
open SumOfThreeCubes

variable {s z h U V d e n a b : ℤ}

theorem decode (hd : d≠0) (he : e≠0)
    (h1 : e*a+d*b=s*d*e) (h2 : (s^2-h)*d*e=3*a*b) :
    ∃ x y : ℤ, x+y=s ∧ x^2-x*y+y^2=h ∧ a=d*x ∧ b=e*y := by
  have hd' : (d:ℚ)≠0 := by exact_mod_cast hd
  have he' : (e:ℚ)≠0 := by exact_mod_cast he
  have h1' : (e:ℚ)*a+d*b=(s:ℚ)*d*e := by exact_mod_cast h1
  have h2' : ((s:ℚ)^2-h)*d*e=3*(a:ℚ)*b := by exact_mod_cast h2
  let x := (a:ℚ)/d
  let y := (b:ℚ)/e
  have hs : x+y=s := by
    unfold x y
    field_simp
    linear_combination h1'
  have ht : (s:ℚ)^2-h=3*x*y := by
    unfold x y
    field_simp
    linear_combination h2'
  have hp : x^2-x*y+y^2=h := by linear_combination (x+y+s)*hs+ht
  obtain ⟨p,q,hx,hy⟩ := CurveScale.pair_integral hs hp
  rw [hx,hy] at hs hp
  have h3 : (a:ℚ)=(d:ℚ)*p := (div_eq_iff hd').mp hx |>.trans (mul_comm _ _)
  have h4 : (b:ℚ)=(e:ℚ)*q := (div_eq_iff he').mp hy |>.trans (mul_comm _ _)
  exact ⟨p,q,by exact_mod_cast hs,by exact_mod_cast hp,by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem short (hs : IsCoprime s (3*z)) (hz : z≠0) (hp : U*V=M s z h)
    (hd : d≠0) (he : e≠0) (hc : 9*z^3 ∣ e*U-d*s^4)
    (hb : |Q s z U V e d|<27*z^6) :
    ∃ x y : ℤ, x+y=s ∧ x^2-x*y+y^2=h ∧ e*U=d*F s z x ∧ d*V=e*F s z y := by
  have hq : Q s z U V e d=0 := by
    by_contra hn
    exact hb.not_ge (Int.le_of_dvd (abs_pos.mpr hn)
      (by simpa only [abs_of_nonneg (show 0 ≤ 27*z^6 by positivity)] using
        (abs_dvd_abs ..).mpr (quantized hs hz hp hc)))
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb'⟩ := partner hs hp ha
  have h1 : e*a+d*b=s*d*e := by
    apply mul_left_cancel₀ (show 9*z^3≠0 by positivity)
    linear_combination hq-evaluate ha hb'
  have h2 : (s^2-h)*d*e=3*a*b := by
    apply mul_left_cancel₀ (show 3*z^3≠0 by positivity)
    linear_combination s^4*h1-index hz hp ha hb'
  obtain ⟨x,y,hx,hy,ea,eb⟩ := decode hd he h1 h2
  refine ⟨x,y,hx,hy,?_,?_⟩ <;> unfold F
  · linear_combination ha+9*z^3*ea
  · linear_combination hb'+9*z^3*eb

theorem sufficient (hs : IsCoprime s (3*z)) (hz : z≠0) (hn : n-z^3=s*h)
    (hp : U*V=M s z h) (hd : d≠0) (he : e≠0) (hc : 9*z^3 ∣ e*U-d*s^4)
    (hb : |Q s z U V e d|<27*z^6) : IsSumOfThreeCubes n := by
  obtain ⟨x,y,hx,hy,_,_⟩ := short hs hz hp hd he hc hb
  exact ⟨x,y,z,by linear_combination hn-h*hx-(x+y)*hy⟩

#print axioms decode
#print axioms short
#print axioms sufficient

end ThreeCubesResearch.ID.Reciprocal
