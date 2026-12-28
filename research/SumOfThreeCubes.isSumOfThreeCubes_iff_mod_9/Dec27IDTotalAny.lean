import Dec27IDTotalExact

/-! Independent integral scales on the two complementary factors.
An auxiliary pair L,M can change the plane without changing the prescribed
exact denominator D. -/
namespace ThreeCubesResearch.ID.TotalDen

open RyleySquareDenominator

theorem product_level {R : Type*} [CommRing R] {s a b c : R}
    (h : a+b+c=2*s) :
    (s-a)^3+(s-b)^3+(s-c)^3=s^3-3*a*b*c := by
  rw [show c=2*s-(a+b) by linear_combination h]
  ring

theorem unequal_transfer {R : Type*} [CommRing R] {d l m x y z s : R}
    (h1 : x+y+d^3*l*m*z=2*d*s) (h2 : l*x+m*y+z=2*s) :
    (d*s-x)^3+(d*s-y)^3+(d*s-d^3*l*m*z)^3 =
      d^3*((s-l*x)^3+(s-m*y)^3+(s-z)^3) := by
  rw [mul_assoc 2 d s] at h1
  rw [product_level h1,product_level h2]
  ring

theorem supplied {d : ℕ} {l m x y z s n : ℤ} (hd : 0 < d)
    (h1 : x+y+(d:ℤ)^3*l*m*z=2*d*s) (h2 : l*x+m*y+z=2*s)
    (hn : s^3-3*(l*x)*(m*y)*z=n) (hc : IsCoprime (d:ℤ) x) :
    let a := ((d:ℚ)*s-x)/d
    let b := ((d:ℚ)*s-y)/d
    let c := ((d:ℚ)*s-(d:ℚ)^3*l*m*z)/d
    commonDen a b c=d ∧ a^3+b^3+c^3=n ∧ a+b+c=s ∧
    (s-l*x)^3+(s-m*y)^3+(s-z)^3=n := by
  have he := (product_level h2).trans hn
  have hh := unequal_transfer h1 h2
  rw [he] at hh
  have hp : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have hi : (x:ℚ)+y+(d:ℚ)^3*l*m*z=2*d*s := by exact_mod_cast h1
  have hf : (((d:ℚ)*s-x)/d)^3+(((d:ℚ)*s-y)/d)^3+
      (((d:ℚ)*s-(d:ℚ)^3*l*m*z)/d)^3=n := by
    field_simp
    have hq : ((d:ℚ)*s-x)^3+((d:ℚ)*s-y)^3+((d:ℚ)*s-(d:ℚ)^3*l*m*z)^3=(d:ℚ)^3*n :=
      by exact_mod_cast hh
    linear_combination hq
  refine ⟨exact_input (u:=x) (v:=y) hf ?_ ?_ hc,hf,?_,he⟩
  all_goals field_simp; linear_combination -hi

theorem no_boundary {d l m x y z s : ℚ} (hd : 1≤d) (hl : 1<l) (hm : 1 < m)
    (hne : l≠m)
    (h1 : x+y+d^3*l*m*z=2*d*s) (h2 : l*x+m*y+z=2*s)
    (he : s^3-3*(l*x)*(m*y)*z=0) :
    x=0 ∧ y=0 ∧ z=0 ∧ s=0 := by
  have hs := zero_sum ((product_level h2).trans he)
  have hs0 : s=0 := by linear_combination hs+h2
  subst s
  have hd3 : 1≤d^3 := one_le_pow₀ hd
  have hd' : 1<d^3*l*m := by
    have hdl : 1<d^3*l := by nlinarith
    nlinarith
  have hm' : d^3*l*m*m-1≠0 := by nlinarith
  have hl' : d^3*l*m*l-1≠0 := by nlinarith
  have hxy : x=0 ∨ y=0 ∨ z=0 := by
    by_contra! h
    have hv := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (3:ℚ)≠0)
      (mul_ne_zero (by linarith : l≠0) h.1))
      (mul_ne_zero (by linarith : m≠0) h.2.1)) h.2.2
    exact hv (by linear_combination -he)
  have hz : z=0 := by
    rcases hxy with hx|hy|h
    · apply (mul_eq_zero.mp (show (d^3*l*m*m-1)*z=0 from ?_)).resolve_left hm'
      linear_combination m*h1-h2+(l-m)*hx
    · apply (mul_eq_zero.mp (show (d^3*l*m*l-1)*z=0 from ?_)).resolve_left hl'
      linear_combination l*h1-h2+(m-l)*hy
    · exact h
  have hx : x=0 := by
    apply (mul_eq_zero.mp (show (l-m)*x=0 from ?_)).resolve_left (sub_ne_zero.mpr hne)
    linear_combination h2-m*h1+(m*d^3*l*m-1)*hz
  exact ⟨hx,by linear_combination h1-hx-d^3*l*m*hz,hz,rfl⟩

#print axioms product_level
#print axioms unequal_transfer
#print axioms supplied
#print axioms no_boundary
end ThreeCubesResearch.ID.TotalDen
