import Dec27IDSplitIdentity
import Dec27CurveScale
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Integral test using just the quartic denominator and a divisor. -/
namespace ThreeCubesResearch.ID.SplitForm
open SumOfThreeCubes

private theorem decode {n A E d z h : ℚ} (hne : A*E*d≠0)
    (he : 4*n*d^3=4*z^3+S A E^3+4*h^2) :
    ∃ x y : ℚ, x+y=S A E/d ∧ x-y=h/(9*A*E*d) ∧ x^3+y^3+(z/d)^3=n := by
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hd := right_ne_zero_of_mul hne
  let s := S A E/d
  let w := h/(9*A*E*d)
  have hw : 4*n = 4*(z/d)^3+s^3+3*s*w^2 := by
    unfold s w S
    unfold S at he
    field_simp
    linear_combination 81*he
  refine ⟨(s+w)/2,(s-w)/2,by change _=s;ring,by change _=w;ring,?_⟩
  linear_combination -hw/4

theorem point {n X Y A E : ℚ} (hc : C n X Y A E=0 ∨ L n X Y A E=0)
    (hne : A*E*D n X Y A E ≠ 0) :
    ∃ x y : ℚ, x+y=S A E/D n X Y A E ∧
      x-y=H n X Y A E/(9*A*E*D n X Y A E) ∧ x^3+y^3+(Z n X Y A E/D n X Y A E)^3=n :=
  decode hne (scaled n X Y A E hc)

theorem integral {n X Y A E s z : ℤ} (hc : C n X Y A E=0 ∨ L n X Y A E=0)
    (hne : A*E*D n X Y A E ≠ 0)
    (hs : D n X Y A E*s=S A E) (hz : D n X Y A E*z=Z n X Y A E)
    (hq : s ∣ n-z^3) :
    ∃ a b : ℤ, a+b=s ∧ a^3+b^3+z^3=n := by
  have hd : (((D n X Y A E):ℤ):ℚ)≠0 := by exact_mod_cast right_ne_zero_of_mul hne
  have hne' : (A:ℚ)*E*D n X Y A E≠0 := by exact_mod_cast hne
  have he : 4*(n:ℚ)*D n X Y A E^3=4*(((Z n X Y A E):ℤ):ℚ)^3+
      S (A:ℚ) E^3+4*(((H n X Y A E):ℤ):ℚ)^2 := by
    unfold S
    have h := scaled n X Y A E hc
    unfold S at h
    exact_mod_cast h
  obtain ⟨x,y,hxy,_,h⟩ := decode hne' he
  have hs' : (((S A E):ℤ):ℚ)=S (A:ℚ) E := by simp [S]
  have hs0 : (S (A:ℚ) E)≠0 := by
    have ha := left_ne_zero_of_mul (left_ne_zero_of_mul hne')
    have hb := right_ne_zero_of_mul (left_ne_zero_of_mul hne')
    unfold S
    exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ ha)) (pow_ne_zero _ hb)
  have e : x+y=(s:ℚ) := by
    rw [hxy,div_eq_iff hd,←hs',_root_.mul_comm]
    exact_mod_cast hs.symm
  have es : (s:ℚ)≠0 := by rw [←e,hxy];exact div_ne_zero hs0 hd
  rw [←hz,Int.cast_mul,mul_div_cancel_left₀ _ hd] at h
  obtain ⟨q,hq⟩ := hq
  have hq' : (n:ℚ)-z^3=(s:ℚ)*q := by exact_mod_cast hq
  have h0 : x^2-x*y+y^2=(q:ℚ) := by
    apply mul_left_cancel₀ es
    linear_combination h+hq'-(x^2-x*y+y^2)*e
  obtain ⟨a,b,rfl,rfl⟩ := CurveScale.pair_integral e h0
  exact ⟨a,b,by exact_mod_cast e,by exact_mod_cast h⟩

theorem sufficient {n X Y A E s z : ℤ} (hc : C n X Y A E=0 ∨ L n X Y A E=0)
    (hne : A*E*D n X Y A E ≠ 0)
    (hs : D n X Y A E*s=S A E) (hz : D n X Y A E*z=Z n X Y A E)
    (hq : s ∣ n-z^3) : IsSumOfThreeCubes n := by
  obtain ⟨a,b,_,h⟩ := integral hc hne hs hz hq
  exact ⟨a,b,z,h.symm⟩

#print axioms point
#print axioms integral
#print axioms sufficient

end ThreeCubesResearch.ID.SplitForm
