import Dec29FXNormArc

/-! Error estimate at and near the rounded triple root. -/
namespace ThreeCubesResearch.FX.NormArc

private theorem monomial {x C H y t : ℝ} {i j : ℕ}
    (e : 10 ≤ i+3*j) (cp : 0 ≤ C) (hp : 1 ≤ H) (h : j ≤ 6)
    (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hy : |y| ≤ C*t^i) (hx : |x| ≤ H*t^3) :
    |y*x^j| ≤ C*H^6*t^10 := by
  have hn : 0 ≤ H := by linarith
  rw [abs_mul,abs_pow]
  calc
    _ ≤ C*t^i*(H*t^3)^j := by gcongr
    _ = C*H^j*t^(i+3*j) := by rw [mul_pow,pow_add,← pow_mul]; ring
    _ ≤ C*H^6*t^10 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp h) cp)
        (pow_le_pow_of_le_one t0 t1 e) (by positivity) (by positivity)

private theorem sum_bound {a b c d e f g S : ℝ}
    (ha : |a| ≤ S) (hb : |b| ≤ S) (hc : |c| ≤ S) (hd : |d| ≤ S)
    (he : |e| ≤ S) (hf : |f| ≤ S) (hg : |g| ≤ S) :
    |a+b+c+d+e+f+g| ≤ 7*S := by
  linarith only [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) d,
    abs_add_le (a+b+c+d) e,abs_add_le (a+b+c+d+e) f,
    abs_add_le (a+b+c+d+e+f) g, ha,hb,hc,hd,he,hf,hg]

theorem rounded {x C H t c a b l R W K Y : ℝ}
    (cp : 0 ≤ C) (hp : 1 ≤ H) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h0 : |f c a b l R W K Y| ≤ C*t^10)
    (h1 : |dr b l R W K Y| ≤ C*t^7)
    (h2 : |drr b l R W Y/2| ≤ C*t^8)
    (h3 : |drrr b R W/6| ≤ C*t^1)
    (h4 : |b*(15*R^2-6*W)| ≤ C*t^0)
    (h5 : |6*b*R| ≤ C*t^0) (h6 : |b| ≤ C*t^0)
    (hx : |x| ≤ H*t^3) :
    |f c a b l (R+x) W K Y| ≤ 7*(C*H^6*t^10) := by
  rw [taylor]
  apply sum_bound
  · simpa only [pow_zero,mul_one] using
      monomial (j:=0) (by decide) cp hp (by decide) t0 t1 h0 hx
  · simpa only [pow_one] using
      monomial (j:=1) (by decide) cp hp (by decide) t0 t1 h1 hx
  · exact monomial (by decide) cp hp (by decide) t0 t1 h2 hx
  · exact monomial (by decide) cp hp (by decide) t0 t1 h3 hx
  · exact monomial (by decide) cp hp (by decide) t0 t1 h4 hx
  · exact monomial (by decide) cp hp (by decide) t0 t1 h5 hx
  · exact monomial (by decide) cp hp (by decide) t0 t1 h6 hx

theorem scale {d γ : ℝ} (h : 966/17+72*d < γ) :
    1+12*(12/17+d) < γ/6 := by linarith

#print axioms rounded
#print axioms scale
end ThreeCubesResearch.FX.NormArc
