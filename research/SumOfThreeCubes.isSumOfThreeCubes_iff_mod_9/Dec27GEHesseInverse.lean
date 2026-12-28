import Dec27GEHesseSwitch
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Int

/-! Denominators in the quadratic conjugate construction. -/

namespace ThreeCubesResearch.GESwitch

variable {a b n X L : ℤ}

theorem sextic {x p : ℚ}
    (hr : a*(p^3 - 2*x^3 - n) = 3*b*((n:ℚ)+x^3))
    (hx : (b:ℚ)*X = -(a+(b:ℚ))*x)
    (hp : (b:ℚ)*L = a*p) :
    n*a^2*(a+3*b)*(a+b)^3=b^3*(L^3*(a+b)^3+(2*a+3*b)*X^3*a^2) := by
  apply Int.cast_injective (α:=ℚ)
  push_cast
  have px := congrArg (fun z : ℚ => z^3) hx
  have pp := congrArg (fun z : ℚ => z^3) hp
  linear_combination -(a:ℚ)^2*(a+b)^3*hr -(a+(b:ℚ))^3*pp -
    (2*a+3*(b:ℚ))*(a:ℚ)^2*px

theorem denominators (cp : IsCoprime a b)
    (hs : n*a^2*(a+3*b)*(a+b)^3=b^3*(L^3*(a+b)^3+(2*a+3*b)*X^3*a^2)) :
    b^3 ∣ n ∧ a+b ∣ X ∧ a^2 ∣ L^3 := by
  have c₁ : IsCoprime (a+b) b := by simpa using cp.add_mul_left_left 1
  have c₂ : IsCoprime (a+b) a := by simpa using cp.symm.mul_add_left_left 1
  have c₃ : IsCoprime (a+3*b) b := cp.add_mul_right_left 3
  have c₄ : IsCoprime (a+b) (2*a+3*b) := by
    rw [show 2*a+3*b = b+(a+b)*2 by ring]
    exact c₁.add_mul_left_right 2
  constructor
  · have hv : b^3 ∣ n*a^2*(a+3*b)*(a+b)^3 := ⟨_, hs⟩
    have hw := (show IsCoprime (b^3) ((a+b)^3) from
      c₁.symm.pow_left.pow_right).dvd_of_dvd_mul_right hv
    have hz := (show IsCoprime (b^3) (a+3*b) from c₃.symm.pow_left).dvd_of_dvd_mul_right hw
    exact (show IsCoprime (b^3) (a^2) from cp.symm.pow_left.pow_right).dvd_of_dvd_mul_right hz
  constructor
  · apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    apply (show IsCoprime ((a+b)^3) (b^3*(2*a+3*b)*a^2) from
      ((c₁.pow_right.mul_right c₄).mul_right c₂.pow_right).pow_left).dvd_of_dvd_mul_left
    exact ⟨n*a^2*(a+3*b)-b^3*L^3, by linear_combination -hs⟩
  · apply (show IsCoprime (a^2) (b^3*(a+b)^3) from
      (cp.pow_right.mul_right c₂.symm.pow_right).pow_left).dvd_of_dvd_mul_left
    exact ⟨n*(a+3*b)*(a+b)^3-b^3*(2*a+3*b)*X^3, by linear_combination -hs⟩


private theorem cubic {q : ℚ} {r z : ℤ}
    (h : q^3=(r:ℚ)*q+z) : ∃ t : ℤ, q=t := by
  let D := (q.den:ℤ)
  have num : (q.num:ℚ) = q*D := by unfold D; rw [Int.cast_natCast,Rat.mul_den_eq_num]
  have dvd : D∣q.num^3 := by
    refine ⟨r*q.num*D+z*D^2,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [num]
    linear_combination (D:ℚ)^3*h
  have cp : IsCoprime D (q.num^3) := q.isCoprime_num_den.symm.pow_right
  obtain ⟨k,hk⟩ := cp.dvd_of_dvd_mul_left (z:=1) (by simpa using dvd)
  refine ⟨k*q.num,?_⟩
  push_cast
  have hw : (1:ℚ) = (D:ℚ)*k := by exact_mod_cast hk
  rw [num]
  linear_combination q*hw

theorem inverse_x {x p : ℚ} (b0 : b ≠ 0) (cp : IsCoprime a b)
    (hr : a*(p^3 - 2*x^3 - n) = 3*b*((n:ℚ)+x^3))
    (hx : (b:ℚ)*X = -(a+(b:ℚ))*x)
    (hp : (b:ℚ)*L = a*p) :
    ∃ z : ℤ, x=z := by
  have nb : (b:ℚ)≠0 := Int.cast_ne_zero.mpr b0
  by_cases nz : a+b = 0
  · have ha : a= -b := by omega
    rw [ha] at hr hp
    push_cast at hr hp
    have e : p= -(L:ℚ) := by
      apply mul_left_cancel₀ nb
      linear_combination hp
    rw [e] at hr
    apply cubic (r:=0) (z:=L^3-2*n)
    apply mul_left_cancel₀ nb
    push_cast
    linear_combination -hr
  obtain ⟨r,he⟩ := (denominators cp (sextic hr hx hp)).2.1
  refine ⟨-b*r,?_⟩
  rw [he] at hx
  push_cast at hx ⊢
  apply mul_left_cancel₀ (show (a:ℚ)+b≠0 by exact_mod_cast nz)
  linear_combination hx

theorem inverse_p {x p d : ℚ} {δ : ℤ} (cp : IsCoprime a b)
    (hs : 4*(n:ℚ) = 4*x^3+p^3-9*p*d^2)
    (hz : ∃ z : ℤ, x=z)
    (hp : (b:ℚ)*L = a*p)
    (hd : (b:ℚ)*δ = (a+2*(b:ℚ))*d) :
    ∃ y : ℤ, 2*p=y := by
  obtain ⟨z,rfl⟩ := hz
  have e : (((a:ℚ)+2*b)*p)^3 =
      ((9*(b*δ)^2:ℤ):ℚ)*(((a:ℚ)+2*b)*p)+((4*(a+2*b)^3*(n-z^3):ℤ):ℚ) := by
    push_cast
    linear_combination -((a:ℚ)+2*b)^3*hs -
      9*((a:ℚ)+2*b)*p*((b:ℚ)*δ+(a+2*b)*d)*hd
  obtain ⟨r,hr⟩ := cubic e
  obtain ⟨u,v,cp⟩ := cp
  have hc : (u:ℚ)*a+(v:ℚ)*b=1 := by exact_mod_cast cp
  refine ⟨2*u*b*L+v*(r-b*L),?_⟩
  push_cast
  linear_combination -2*p*hc + ((v:ℚ)-2*u)*hp + (v:ℚ)*hr

#print axioms inverse_x
#print axioms inverse_p
#print axioms sextic
#print axioms denominators
end ThreeCubesResearch.GESwitch
