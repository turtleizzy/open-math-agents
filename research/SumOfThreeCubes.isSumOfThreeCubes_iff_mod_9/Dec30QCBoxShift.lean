import Dec30QCBoxHeight

/-! Passing from the class of 5 to three rational squares. -/
namespace ThreeCubesResearch.QC

namespace Box

private theorem multiple {m : ℕ} {q : ℚ} (h : (m:ℚ) = 5*q^2) : 5∣m := by
  have hs : IsSquare (5*m) := by
    apply Rat.isSquare_natCast_iff.mp
    rw [Nat.cast_mul,h]
    exact ⟨5*q,by norm_num;ring⟩
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨k,hk⟩ := Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ r^2 by rw [← hr];simp)
  refine ⟨k^2,Nat.mul_left_cancel (show 0 < 5 by decide) ?_⟩
  rw [hr,hk]
  ring

theorem multiple_five {u : ℚ} {c d e a : ℕ} (hc : Class 5 u)
    (he : d+e = c) (h₁ : (u+1)*d = c) (h₂ : (u+16)*a^2 = (e:ℚ)*c) :
    5∣c := by
  obtain ⟨_,y,z,_,_,_,_,hy,hz⟩ := hc
  have hd : 5 ∣ d*c := by
    apply multiple (q:=y*d)
    rw [Nat.cast_mul,← h₁,hy]
    ring
  have he' : 5 ∣ e*c := by
    apply multiple (q:=z*a)
    rw [Nat.cast_mul,← h₂,hz]
    ring
  apply Nat.prime_five.dvd_of_dvd_pow (n:=2)
  have h := Nat.dvd_add hd he'
  rwa [← add_mul,he,← sq] at h

private theorem shift_id {u x y z : ℚ} (h : u = x^2)
    (hy : u+1 = 5*y^2) (hz : u+16 = 5*z^2) :
    (5*y*z)^2 = (u+1)*(u+16) ∧
    4*(5*y*z+5*x)^2+(u-4)^2 = (5*(x*z+4*y))^2 ∧
    4*(5*y*z+5*x)^2+16*(u-4)^2 = (10*(x*y+z))^2 := by
  refine ⟨?_,?_,?_⟩
  · rw [hy,hz]
    ring
  · linear_combination (25*z^2-100)*h + (80-20*z^2)*hy + (u-4)*hz
  · linear_combination (100*y^2-100)*h + (16*u-64)*hy + (20-20*y^2)*hz

theorem shift {u a c : ℚ} (hc : Class 5 u) (hu : 4 < u)
    (ha : 0 < a) (hc' : 5*a < c)
    (he : (u+1)*(u+16)*a^2 = c^2*u) :
    Class 1 (4*(c+5*a)/(c-5*a)) := by
  obtain ⟨x,y,z,hx,hy,hz,h,h₁,h₂⟩ := hc
  obtain ⟨e₁,e₂,e₃⟩ := shift_id h h₁ h₂
  have cp : 0 < c := by linarith
  have e₄ : 5*y*z*a = c*x := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,e₁,he,h,mul_pow]
  have e₅ : (5*y*z+5*x)*(5*y*z-5*x) = (u-4)^2 := by
    linear_combination e₁+25*h
  have e₆ : 4*(c+5*a)/(c-5*a) = 4*(5*y*z+5*x)^2/(u-4)^2 := by
    have cu := sub_pos.mpr hc'
    have up := sub_pos.mpr hu
    apply (div_eq_div_iff cu.ne' (pow_ne_zero _ up.ne')).mpr
    rw [← e₅]
    linear_combination 40*(5*y*z+5*x)*e₄
  have up := sub_pos.mpr hu
  rw [e₆]
  refine ⟨2*(5*y*z+5*x)/(u-4), 5*(x*z+4*y)/(u-4), 10*(x*y+z)/(u-4),
    by positivity,by positivity,by positivity,?_,?_,?_⟩
  · rw [div_pow,mul_pow]; norm_num
  · rw [one_mul,div_pow,← e₂,add_div,div_self (pow_ne_zero _ up.ne')]
  · rw [one_mul,div_pow,← e₃,add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ up.ne')]

#print axioms multiple_five
#print axioms shift

end Box

end ThreeCubesResearch.QC
