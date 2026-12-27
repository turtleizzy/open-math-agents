import Dec27HermitianFree

/-! A lower bound for the first coordinate of zeros of a quadratic form.
The congruence comes from the pair sum dividing a multiple of the level difference. -/
namespace ThreeCubesResearch.RayConic

structure Window (n s z : ℤ) : Prop where
  left : -s < z
  right : z ≤ 0
  level : n ≤ s^2
  strict : n < s^3

structure Zero (n s z d t l r : ℤ) : Prop where
  pos : 0 < d
  plane : s^2*l+z^3*t=n*s*d
  cone : t^2+3*r^2=4*d*l

variable {n s z d t l r c w : ℤ}

theorem Window.pos (h : Window n s z) : 0 < s := by
  have h1 := h.left
  have h2 := h.right
  omega

theorem Window.gap (h : Window n s z) : s^2 ≤ s^3+z^3 := by
  have hz : 0 ≤ -z := by linarith only [h.right]
  have hm : 0 ≤ s-1+z := by linarith only [h.left]
  have hs := h.pos
  have e : 0 ≤ -z*s+z^2 := by positivity
  linarith only [e,mul_nonneg hm (add_nonneg (sq_nonneg s) e)]

theorem Zero.ineq (q : Zero n s z d t l r) :
    s^2*t^2+4*z^3*d*t ≤ 4*n*s*d^2 := by
  have e : s^2*t^2+4*z^3*d*t+3*(s*r)^2=4*n*s*d^2 := by
    linear_combination s^2*q.cone + 4*d*q.plane
  linarith only [e,sq_nonneg (s*r)]

theorem Zero.window (q : Zero n s z d t l r) (h : Window n s z) :
    |t-s*d| < 3*s*d := by
  have hs := h.pos
  have hd := q.pos
  rw [abs_lt]
  constructor
  · by_contra! hn
    have ht : t ≤ -2*s*d := by linarith only [hn]
    have hz : z^3 ≤ 0 := by
      linarith only [mul_nonpos_of_nonpos_of_nonneg h.right (sq_nonneg z)]
    have hz' := mul_nonneg_of_nonpos_of_nonpos hz
      (mul_nonpos_of_nonneg_of_nonpos hd.le (show t ≤ 0 by
        linarith only [ht,mul_pos hs hd]))
    have hs' := mul_nonneg (show 0 ≤ s^2*(-2*s*d-t) from
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht))
      (show 0 ≤ 2*s*d-t by linarith only [ht,mul_pos hs hd])
    have he := mul_lt_mul_of_pos_right h.strict (show 0 < s*d^2 by positivity)
    linarith only [q.ineq,hs',he,hz']
  · by_contra! hn
    have ht : 4*s*d ≤ t := by linarith only [hn]
    have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hi := mul_nonneg (show 0 ≤ s^2*t by positivity) (sub_nonneg.mpr ht)
    have hg := mul_le_mul_of_nonneg_right h.gap (show 0 ≤ d*t by positivity)
    have hm := mul_le_mul_of_nonneg_right h.level (show 0 ≤ s*d^2 by positivity)
    have hv := mul_le_mul_of_nonneg_left ht (show 0 ≤ s^2*d by positivity)
    linarith only [q.ineq,hi,hg,hm,hv,show 0 < s^3*d^2 by positivity]

theorem Zero.modulus (q : Zero n s z d t l r) (hv : s ∣ c*(n-z^3)) :
    s^2 ∣ c*z^3*(t-s*d) := by
  obtain ⟨k,hk⟩ := hv
  exact ⟨k*d-c*l,by linear_combination c*q.plane+s*d*hk⟩

theorem Zero.capture (q : Zero n s z d t l r) (h : Window n s z)
    (hw : 0 < w) (hdiv : s^2 ∣ w*(t-s*d)) (hs : 3*w*d ≤ s) : t=s*d := by
  have hp := h.pos
  have hb := mul_lt_mul_of_pos_left (q.window h) hw
  have hlt : |w*(t-s*d)| < s^2 := by
    rw [abs_mul,abs_of_pos hw]
    linarith only [hb,mul_le_mul_of_nonneg_left hs hp.le]
  by_contra hne
  have hnz := mul_ne_zero hw.ne' (sub_ne_zero.mpr hne)
  exact hlt.not_ge (Int.le_of_dvd (abs_pos.mpr hnz) (by
    simpa only [abs_of_nonneg (sq_nonneg s)] using (abs_dvd_abs ..).mpr hdiv))

theorem Zero.automatic (q : Zero n s z d t l r) (hv : s ∣ c*(n-z^3)) :
    s^2 ∣ (c*n)^2*(t-s*d) := by
  obtain ⟨k,hk⟩ := q.modulus hv
  obtain ⟨j,hj⟩ := hv
  refine ⟨c*(2*n-z^3)*k + j^2*(t-s*d),?_⟩
  linear_combination c*(2*n-z^3)*hk+(t-s*d)*(c*(n-z^3)+s*j)*hj

#print axioms Zero.capture
#print axioms Zero.automatic
end ThreeCubesResearch.RayConic
