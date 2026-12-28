import Dec27IDOrderReduction

namespace ThreeCubesResearch.ID.Order

theorem linear_lower {A B x y t : ℝ} (ha : 0≤A)
    (ht : t^3+A*t+B=0) (hr : 0<x+y*t) :
    (x+y*t)*(A+3*t^2)*y^2 ≤ 4*(x^3+A*x*y^2-B*y^3) := by
  apply sub_nonneg.mp
  rw [show 4*(x^3+A*x*y^2-B*y^3)-(x+y*t)*(A+3*t^2)*y^2=
    (x+y*t)*((2*x-y*t)^2+3*A*y^2) by linear_combination -4*y^3*ht]
  positivity

theorem unit_lower {A B a b c d e f p n : ℤ} {t H : ℝ}
    (ht : t^3+A*t+B=0) (ha : 0≤(A:ℝ)) (hH : H=A+3*t^2) (hh : 0<H)
    (hp : Prime p) (hd : p ∣ n) (hnd : ¬p^2 ∣ n) (hn : 0<n)
    (he : norm A B a b c=n)
    (hu : norm A B d e f=1) (hy : 1<evalAt t d e f) (hs : 9*(n:ℝ)<H^2)
    (h0 : 9<4*H) :
    H^3 ≤ 36*(n:ℝ)^2*evalAt t d e f := by
  by_contra! hl
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hb : evalAt t d e f * (4*(n:ℝ)/H) < H^2/(9*(n:ℝ)) := by
    rw [←mul_div_assoc,div_lt_div_iff₀ hh (by positivity)]
    linarith only [hl]
  obtain ⟨x,y,z,h1,h2,h3⟩ := orbit ht ha (he.symm ▸ hn) hu hy (by positivity) hb
  have hf := h1.trans he
  have h4 := (div_lt_iff₀ hh).mp h2
  have h5 : 9*(n:ℝ)<evalAt t x y z*H^2 := by
    linarith only [mul_lt_mul_of_pos_left h4 hh,mul_lt_mul_of_pos_left h0 hnr]
  have hz := balanced ht ha hH hh hp hd hnd hnr hf rfl (positive ht ha (hf.symm ▸ hn))
    hs h5 (by linarith only [(lt_div_iff₀ (by positivity)).mp h3])
  subst z
  have hnz := prime_coeff A B x y 0 p hp (by rwa [hf]) (by rwa [hf])
  have hyz : y ≠ 0 := by
    intro hh'
    exact hnz (by simp [w,hh'])
  have hy1 : (1:ℝ)≤(y:ℝ)^2 := by
    have ht : (0:ℤ)<y^2 := sq_pos_of_ne_zero hyz
    exact_mod_cast (show (1:ℤ)≤y^2 by omega)
  have hr := positive ht ha (hf.symm ▸ hn)
  simp only [evalAt,Int.cast_zero,zero_mul,add_zero] at hr h4
  have hh1 := linear_lower ha ht hr
  have hcast : (x:ℝ)^3+A*x*(y:ℝ)^2-B*(y:ℝ)^3=n := by
    exact_mod_cast (show x^3+A*x*y^2-B*y^3=n by unfold norm at hf; linear_combination hf)
  rw [←hH,hcast] at hh1
  linarith only [hh1,h4,mul_le_mul_of_nonneg_left hy1 (mul_nonneg hr.le hh.le)]

#print axioms linear_lower
#print axioms unit_lower
end ThreeCubesResearch.ID.Order
