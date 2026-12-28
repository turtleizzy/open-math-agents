import Dec27IDOrderInterval
import Dec27IDOrderOrbit

/-! A small-unit criterion reducing representation by a ternary norm to the
associated binary form, for levels containing a prime to exponent one. -/

namespace ThreeCubesResearch.ID.Order

theorem to_binary {A B a b c d e f p n : ℤ} {t H : ℝ}
    (ht : t^3+A*t+B=0) (ha : 0≤(A:ℝ)) (hH : H=A+3*t^2) (hh : 0<H)
    (hp : Prime p) (hd : p ∣ n) (hnd : ¬p^2 ∣ n) (hn : 0<n)
    (he : norm A B a b c=n)
    (hu : norm A B d e f=1) (hy : 1<evalAt t d e f)
    (hs : 81*(n:ℝ)^2*evalAt t d e f < H^4) :
    ∃ x y : ℤ, x^3+A*x*y^2-B*y^3=n := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hbound : 9*(n:ℝ)<H^2 := by
    by_contra! h
    have h1 := mul_self_le_mul_self (show 0 ≤ H^2 from sq_nonneg _) h
    have h2 := mul_lt_mul_of_pos_left hy (show 0<81*(n:ℝ)^2 by positivity)
    linarith only [h1,h2,hs]
  have hb : evalAt t d e f * (9*(n:ℝ)/H^2) < H^2/(9*(n:ℝ)) := by
    rw [←mul_div_assoc]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs]
  obtain ⟨x,y,z,h1,h2,h3⟩ := orbit ht ha (he.symm ▸ hn) hu hy (by positivity) hb
  have hf := h1.trans he
  have hz := balanced ht ha hH hh hp hd hnd hnr hf rfl (positive ht ha (hf.symm ▸ hn))
    hbound ((div_lt_iff₀ (by positivity)).mp h2)
    (by linarith only [(lt_div_iff₀ (by positivity)).mp h3])
  subst z
  refine ⟨x,y,?_⟩
  unfold norm at hf
  linear_combination hf

theorem to_cubes {P Q A B a b c d e f p n : ℤ} {t H : ℝ}
    (h1 : A= -6*P*Q) (h2 : B=3*P*Q*(P+Q))
    (ht : t^3+A*t+B=0) (ha : 0≤(A:ℝ)) (hH : H=A+3*t^2) (hh : 0<H)
    (hp : Prime p) (hd : p ∣ n) (hnd : ¬p^2 ∣ n) (hn : 0<n)
    (he : norm A B a b c=n)
    (hu : norm A B d e f=1) (hy : 1<evalAt t d e f)
    (hs : 81*(n:ℝ)^2*evalAt t d e f < H^4) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨x,y,h⟩ := to_binary ht ha hH hh hp hd hnd hn he hu hy hs
  refine ⟨x+Q*y,x+P*y,-(P+Q)*y-x,?_⟩
  rw [h1,h2] at h
  linear_combination h

#print axioms to_binary
#print axioms to_cubes
end ThreeCubesResearch.ID.Order
