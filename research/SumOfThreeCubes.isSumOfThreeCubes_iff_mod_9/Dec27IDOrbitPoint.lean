import Dec27IDOrbit
import Dec27CurveScale
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Integral descent test through a cubic with a rational root. -/
namespace ThreeCubesResearch.ID.Orbit
open SumOfThreeCubes

theorem decode {n s z : ℤ} {d h r : ℚ}
    (hne : r*d≠0) (hs : d*s=3*r^2)
    (hz : 4*((n:ℚ)*d^3-h^2)=4*(d*z)^3+27*r^6)
    (hq : s ∣ n-z^3) :
    ∃ x y : ℤ, x+y=s ∧ x^3+y^3+z^3=n := by
  let w := 2*h/(3*r*d)
  have hr := left_ne_zero_of_mul hne
  have hd : d≠0 := right_ne_zero_of_mul hne
  change d*s=3*r^2 at hs
  have e1 : (s:ℚ)=3*r^2/d := (eq_div_iff hd).mpr (mul_comm _ _ |>.trans hs)
  have h0 : (s:ℚ)≠0 := by rw [e1]; exact div_ne_zero (by positivity) hd
  change 4*((n:ℚ)*d^3-h^2)=4*(d*z)^3+27*r^6 at hz
  have e2 : 4*((n:ℚ)-z^3)=(s:ℚ)^3+3*s*w^2 := by
    rw [e1]
    unfold w
    field_simp
    linear_combination hz
  let x := ((s:ℚ)+w)/2
  let y := ((s:ℚ)-w)/2
  have ex : x+y=(s:ℚ) := by unfold x y;ring
  have eq : x^3+y^3+(z:ℚ)^3=n := by unfold x y;linear_combination -e2/4
  obtain ⟨q,hq⟩ := hq
  have hq' : (n:ℚ)-z^3=(s:ℚ)*q := by exact_mod_cast hq
  have hp : x^2-x*y+y^2=(q:ℚ) := by
    apply mul_left_cancel₀ h0
    linear_combination eq+hq'-(x^2-x*y+y^2)*ex
  obtain ⟨X,Y,hx,hy⟩ := CurveScale.pair_integral ex hp
  rw [hx,hy] at ex eq
  exact ⟨X,Y,by exact_mod_cast ex,by exact_mod_cast eq⟩

theorem integral {n s z : ℤ} {a b c e f r : ℚ}
    (hb : a^2=b*f+c^2)
    (hne : r*D (n:ℚ) a b c e f≠0)
    (hs : D (n:ℚ) a b c e f*s=3*r^2)
    (hz : 4*(U (n:ℚ) b c e f^3-V (n:ℚ) a b c e f^2)=4*(D (n:ℚ) a b c e f*z)^3+27*r^6)
    (hq : s ∣ n-z^3) :
    ∃ x y : ℤ, x+y=s ∧ x^3+y^3+z^3=n := by
  rw [←identity (n:=(n:ℚ)) (e:=e) hb] at hz
  exact decode hne hs hz hq

theorem via_root {n s z : ℤ} {a b c e f r w : ℚ}
    (hb : a^2=b*f+c^2) (hv : V (n:ℚ) a b c e f=4*w^3-3*U (n:ℚ) b c e f*w)
    (hw : 2*w*(U (n:ℚ) b c e f-4*w^2)=3*r^3)
    (hne : r*D (n:ℚ) a b c e f≠0)
    (hs : D (n:ℚ) a b c e f*s=3*r^2) (hz : D (n:ℚ) a b c e f*z=U (n:ℚ) b c e f-4*w^2)
    (hq : s ∣ n-z^3) : IsSumOfThreeCubes n := by
  have hj := root hv hw
  rw [←hz] at hj
  obtain ⟨x,y,_,h⟩ := integral hb hne hs hj hq
  exact ⟨x,y,z,h.symm⟩

#print axioms decode
#print axioms integral
#print axioms via_root
end ThreeCubesResearch.ID.Orbit
